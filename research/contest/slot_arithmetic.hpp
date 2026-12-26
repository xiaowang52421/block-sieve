// Packed boundary kernel. The base-2^w limbs are explicit, so the finite
// implementation exercises alignment carries as well as the word algorithm.
// This path is intended for asymptotic inputs and for independent checks.
#pragma once
#include "fold_ring.hpp"
#include <array>
#include <cassert>
#include <deque>
#include <tuple>
#include <utility>

namespace area {
using namespace carry_ring;
using Factors=std::vector<std::pair<int,int>>;

// The compact zeta path stores limbs in uint32_t. Products and carries
// are formed in R first. The earlier R5 test kernel stores R directly.
template<class Limb>
struct BasicPlan {
    using Vec=std::vector<Limb>;
    int L,ell,w,cap,E,q,depth,beta;
    u64 mask;
    std::vector<Vec> powers;
    BasicPlan(u64 n,int digits):L(int(std::bit_width(n))),
        ell(std::max(1,int(std::bit_width(unsigned(L-1))))),
        cap(std::max(1,L/(digits*ell))),q(digits) {}
    void layout(int width,int degree,int levels){
        w=width;E=degree;depth=levels;
        beta=30*q*depth+2;
        mask=(1ULL<<w)-1;
    }

    // C = P^q. Only the low-digit correction needs q>1. In the finite
    // implementation q=3 suffices for both possible alias distances.
    std::size_t length(std::size_t cells) const {return cells*beta;}
    std::size_t limbs(std::size_t bits) const {return (bits+w-1)/w;}
    void prepare() {
        Vec x{1};
        powers.push_back(x);
        for(int i=1;i<=depth;i++) {
            for(int j=0;j<q;j++) {
                R carry=0;
                for(auto& v:x) {
                    R y=R(v)*P+carry;
                    v=y&mask;
                    carry=y>>w;
                }
                while(carry){x.push_back(carry&mask);carry>>=w;}
            }
            powers.push_back(x);
        }
    }
    // Slotwise multiplication by the same C^e. The slot bounds ensure
    // that ordinary word multiplication never carries between slots.
    Vec scale(const Vec& x,int e) const {
        if(e==0 || x.empty())return x;
        std::vector<R> tmp(x.size());
        const auto& b=powers[e];
        for(std::size_t i=0;i<x.size();i++) if(x[i]) {
            if(i+b.size()>x.size())throw std::logic_error("packet scale exceeds word");
            for(std::size_t j=0;j<b.size();j++)tmp[i+j]+=R(x[i])*b[j];
        }
        R carry=0;
        Vec y(x.size());
        for(std::size_t i=0;i<x.size();++i) {
            R t=tmp[i]+carry;
            y[i]=Limb(t&mask);
            carry=t>>w;
        }
        if(carry)throw std::logic_error("packet scale overflow");
        return y;
    }
    // A leaf contains a single slot. Its value is divisible by C^E,
    // even after combining contributions from different v.
    R decode(Vec x) const {
        for(int j=0;j<q*E;++j) {
            u64 rem=0;
            for(auto i=x.rbegin();i!=x.rend();++i) {
                u64 z=(rem<<w)+u64(*i);
                *i=z/P;rem=z%P;
            }
            if(rem)throw std::logic_error("shared exponent did not divide");
        }
        R out=0;
        for(auto i=x.rbegin();i!=x.rend();++i)out=((out<<w)+*i)%power[q];
        return out;
    }
    void subtract(Vec& x,const Vec& y) const {
        R borrow=0;
        for(std::size_t i=0;i<x.size();i++) {
            R z=x[i]+(R(1)<<w)-y[i]-borrow;
            x[i]=z&mask;borrow=1-(z>>w);
        }
        if(borrow)throw std::logic_error("packet subtraction underflow");
    }
    void limits(const Vec& unit,int degree,Vec& guard,Vec& bias) const {
        guard.resize(unit.size());
        insert(guard,beta-1,unit);
        bias=guard;
        subtract(bias,scale(unit,depth-degree));
    }

    // All destinations below are zero or bit-disjoint before insertion.
    void place(Vec& x,std::size_t offset,R v) const {
        std::size_t j=offset/w;
        int s=int(offset%w);
        while(v) {
            x[j++]|=(v<<s)&mask;
            v>>=w-s;
            s=0;
        }
    }
    void insert(Vec& dst,std::size_t where,const Vec& src) const {
        if(src.empty())return;
        std::size_t at=where/w;
        int off=int(where%w);
        R carry=0;
        for(R x:src) {
            R y=(x<<off)|carry;
            if(at<dst.size())dst[at]|=y&mask;
            else if(y)throw std::logic_error("packed input exceeds storage");
            ++at;
            carry=y>>w;
        }
        if(carry) {
            if(at>=dst.size())throw std::logic_error("packed input carry exceeds storage");
            dst[at]|=carry;
        }
    }
    Vec slice(const Vec& x,std::size_t offset,std::size_t count) const {
        Vec v(limbs(count));
        std::size_t j=offset/w;
        int off=int(offset%w);
        for(Limb& y:v) {
            if(j<x.size())y=x[j]>>off;
            if(off && j+1<x.size())y|=(R(x[j+1])<<(w-off))&mask;
            ++j;
        }
        if(count%w)v.back()&=(R(1)<<(count%w))-1;
        return v;
    }
    void add_word(Vec& x,const Vec& y) const {
        R carry=0;
        for(std::size_t j=0;j<x.size();j++) {
            R a=R(x[j])+y[j]+carry;
            x[j]=a&mask;
            carry=a>>w;
        }
        if(carry)throw std::logic_error("unexpected high carry");
    }
    // For each active beta-bit slot, x+y<2*node_modulus<2^(beta-1).
    // A biased subtraction turns the top bit into a comparison flag.
    void merge(Vec& x,const Vec& y,const Vec& bias,const Vec& guard) const {
        if(x.empty()){x=y;return;}
        add_word(x,y);
        Vec shifted=x; add_word(shifted,bias);
        Vec high(x.size());
        for(std::size_t j=0;j<x.size();j++)high[j]=shifted[j]&guard[j];
        Vec ones=slice(high,beta-1,x.size()*w);
        R borrow=0;
        for(std::size_t j=0;j<x.size();j++) {
            R a=high[j]+(R(1)<<w)-ones[j]-borrow;
            borrow=1-(a>>w);
            R take=a&mask;
            x[j]^=(x[j]^shifted[j])&take;
        }
        if(borrow)throw std::logic_error("guard underflow");
    }
};
}
