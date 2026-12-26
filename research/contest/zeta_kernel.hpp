// R6. The low binary axes are coefficients of one packed integer.
// Higher axes are transformed by the weighted subset zeta recurrence.
// A packed scalar product handles all low axes, with no short-word table.
#pragma once
#include "slot_arithmetic.hpp"
#include <memory>

namespace zeta_kernel {
using namespace carry_ring;
using Vec=std::vector<u32>;
struct Plan : area::BasicPlan<u32> {
    u64 strong_limit=1;
    explicit Plan(u64 n,int digits):area::BasicPlan<u32>(n,digits) {
        // 37# > 2*10^12, so all allowed numbers have <=11 different primes.
        const int degree=std::min({L+1,12*ell,11});
        // C^(E+r+2)*2^(2r) bounds one root slot. Since C>2^29
        // the following precision leaves room for all inverse steps.
        layout(std::max(8,4*L/5),degree,3*degree+3+(2*degree+28)/29);
        cap=int(std::bit_floor(unsigned(cap)));
        for(int i=0;i<120 && strong_limit<=2*n;++i)strong_limit*=L;
    }
    u64 estimate(int axes,u64 assignments) const {
        u64 words=limbs(length(cap));
        return assignments*(1+axes+(u64(1)<<axes)/cap)*words*words;
    }
    std::size_t width(int i) const {return length(std::size_t(1)<<i);}
    // Keep only the first 'bits' bits. A block consists of up to cap slots,
    // so that it fits in O(1) words of Theta(log n) bits each. Coefficients
    // are positive here. The number of terms times 2^(2*w) fits in R.
    Vec low_product(const Vec& x,const Vec& y,std::size_t bits) const {
        std::size_t sz=x.size();
        std::vector<R> tmp(sz);
        std::vector<std::size_t> ids;
        for(std::size_t j=0;j<sz;++j)if(y[j])ids.push_back(j);
        for(std::size_t i=0;i<sz;++i)if(x[i]) {
            for(std::size_t j:ids) {
                if(i+j>=sz)break;
                tmp[i+j]+=R(x[i])*y[j];
            }
        }
        R carry=0;
        Vec z(sz);
        for(std::size_t i=0;i<sz;i++){
            R v=tmp[i]+carry;
            carry=v>>w;
            z[i]=u32(v&mask);
        }
        if(bits%w)z.back()&=(R(1)<<(bits%w))-1;
        return z;
    }
    Vec root_product(const Vec& x,const Vec& y,int axes) const {
        std::size_t total=width(axes),block=std::min(total,length(cap));
        Vec out(limbs(total));
        for(std::size_t k=0;k<total;k+=block) {
            Vec left=slice(x,k,block),right=slice(y,k,block);
            insert(out,k,low_product(left,right,block));
        }
        return scale(out,E-axes);
    }
};

struct Stats {
    u64 calls=0,root_cells=0,high_packets=0,split_nodes=0,keys=0,products=0,outputs=0;
    u64 low_axes=0,high_axes=0,assignments=0,hits=0,high_subtractions=0;
};
struct Record {
    int level,base=0;
    std::array<Vec,16> f,g;
    std::array<Vec,32> pending;
    Record* child[2]{};
    explicit Record(int i):level(i){}
};
struct Limits {Vec unit,guard,bias,modulus;};

class Atlas {
    Plan p;
    int A,T,cache_end;
    const u64* w;
    const std::vector<int>& tag;
    Stats& stats;
    std::vector<std::vector<std::vector<Record*>>> index;
    std::vector<Record*> leaves;
    std::deque<Record> permanent,local;
    std::vector<Limits> bounds;
    std::vector<u64> prefix;
    int rank=0;

    void prepare_bounds(int axes) {
        while(int(bounds.size())<=axes) {
            int i=int(bounds.size());
            Limits b;
            b.unit.resize(p.limbs(p.width(i)));
            if(i==0)b.unit[0]=1;
            else {
                p.insert(b.unit,0,bounds.back().unit);
                p.insert(b.unit,p.width(i-1),bounds.back().unit);
            }
            p.limits(b.unit,i,b.guard,b.bias);
            b.modulus=p.scale(b.unit,p.depth-i);
            bounds.push_back(std::move(b));
        }
    }

    // Low axes concatenate (L,C*R). Higher axes concatenate (L,L+C*R).
    void join(std::array<Vec,16>& dst,const std::array<Vec,16>& left,
              const std::array<Vec,16>& right,int i) const {
        const std::size_t half=p.width(i-1);
        const bool high=(1<<i)>p.cap;
        for(int c=0;c<16;c++) {
            if(left[c].empty() && right[c].empty())continue;
            Vec& packed=dst[c];
            packed.resize(p.limbs(2*half));
            p.insert(packed,0,left[c]);
            Vec upper=p.scale(right[c],1);
            if(high && !left[c].empty()) {
                if(upper.empty())upper=left[c];
                else p.add_word(upper,left[c]);
            }
            p.insert(packed,half,upper);
        }
    }

    // d = u * prefix[i] is squarefree. Its first i primes specify the
    // remaining low axes. 'stride' contains only powerful-part primes.
    Record* fetch(int stride,u64 u,int i) {
        if(u64(stride)*u>u64(T))return nullptr;
        u64 d=u*prefix[i],top=d*stride;
        if(top<u64(A))return nullptr;
        // A leaf depends only on the actual integer index, even when
        // reached through different assignments of the powerful part.
        const bool cached=!i || top<=u64(cache_end);
        if(!i) {
            if(leaves[top]) {
                ++stats.hits;
                return leaves[top];
            }
        } else if(cached) {
            auto& by_value=index[stride];
            if(by_value.empty())by_value.resize(cache_end/stride+1);
            auto& by_level=by_value[d];
            if(by_level.size()<=std::size_t(i))by_level.resize(i+1);
            if(by_level[i]) {
                ++stats.hits;
                return by_level[i];
            }
        }
        Record rec(i);
        if(i==0) {
            int t=int(top),col=tag[t]&15;
            rec.base=t;
            auto put=[&](Vec& z,u32 value){
                z.resize(p.limbs(p.width(0)));
                p.place(z,0,value);
            };
            put(rec.f[col],u32(w[t]));
            put(rec.g[col],u32(w[t]>>32));
        } else {
            rec.child[0]=fetch(stride,u,i-1);
            rec.child[1]=fetch(stride,u*(prefix[i]/prefix[i-1]),i-1);
            static const std::array<Vec,16> empty{};
            auto l=rec.child[0],r=rec.child[1];
            join(rec.f,l?l->f:empty,r?r->f:empty,i);
            join(rec.g,l?l->g:empty,r?r->g:empty,i);
            if((1<<i)>p.cap)++stats.high_axes;
            else ++stats.low_axes;
        }
        if(cached) {
            ++stats.keys;
            permanent.push_back(std::move(rec));
            if(!i)return leaves[top]=&permanent.back();
            return index[stride][d][i]=&permanent.back();
        }
        ++stats.split_nodes;
        local.push_back(std::move(rec));
        return &local.back();
    }
    void update(Record* node,int color,const Vec& value) {
        const auto& b=bounds[node->level];
        p.merge(node->pending[color],value,b.bias,b.guard);
    }
    template<class Emit>
    void drain(std::deque<Record>& nodes,const Emit& emit) {
        for(auto it=nodes.rbegin();it!=nodes.rend();++it) {
            int i=it->level;
            for(int c=0;c<32;c++) {
                const Vec& v=it->pending[c];
                if(v.empty())continue;
                if(!i) {
                    emit(it->base,c,p.decode(v));
                    ++stats.outputs;
                    continue;
                }
                std::size_t half=p.width(i-1);
                Vec x=p.slice(v,0,half),y=p.slice(v,half,half);
                auto lo=it->child[0],hi=it->child[1];
                if((1<<i)<=p.cap) {
                    // Low coefficient i is read in complement order.
                    if(lo)update(lo,c,y);
                    if(hi)update(hi,c,p.scale(x,1));
                } else {
                    // Signed adjoint. Add B_i before taking y-x. The child
                    // bound B_(i-1) = C*B_i also accommodates C*y.
                    if(lo) {
                        Vec diff=p.slice(bounds[i].modulus,0,half);
                        p.add_word(diff,y);
                        p.subtract(diff,x);
                        update(lo,c,diff);
                        ++stats.high_subtractions;
                    }
                    if(hi)update(hi,c,p.scale(y,1));
                }
            }
        }
        nodes.clear();
    }

public:
    Atlas(Plan plan,int m_,int A_,int T_,const u64* w_,const std::vector<int>& input_tag,
          Stats& s):p(std::move(plan)),A(A_),T(T_),
          cache_end(std::max(1,m_/(p.ell*p.ell*p.ell))),w(w_),tag(input_tag),stats(s),
          index(cache_end+1),leaves(T_+1) {
        p.prepare();
    }
    void begin(const std::vector<int>& primes) {
        rank=int(primes.size());
        if(rank>p.E)throw std::logic_error("excess squarefree rank");
        ++stats.calls;
        prepare_bounds(rank);
        prefix.assign(1,1);
        for(int prime:primes)prefix.push_back(prefix.back()*prime);
    }
    template<class Emit>
    void apply(int a,int b,int c,bool positive,bool low_digits,const Emit& emit) {
        Record* dest=fetch(c,1,rank);
        if(dest) {
            auto rf=fetch(a,1,rank),rg=fetch(b,1,rank);
            if(rf && rg) {
                ++stats.assignments;
                stats.root_cells+=u64(1)<<rank;
                stats.high_packets+=std::max(1,(1<<rank)/p.cap);
                for(int x=0;x<16;x++)if(!rf->f[x].empty())
                    for(int y=0;y<16;y++)if(!rg->g[y].empty()) {
                        if(low_digits && !((x|y)&1))continue;
                        int code=((x+y)&15)+(positive?0:16);
                        update(dest,code,p.root_product(rf->f[x],rg->g[y],rank));
                        ++stats.products;
                    }
            }
        }
        drain(local,emit);
    }
    template<class Emit>
    void finish(const Emit& emit){drain(permanent,emit);}
};
}
