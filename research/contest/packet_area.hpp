// R5 kernel retained for its direct cross-checks.
#pragma once
#include "slot_arithmetic.hpp"
namespace area {
struct Plan : BasicPlan<R> {
    explicit Plan(u64 n,int digits=1):BasicPlan<R>(n,digits) {
        const int degree=std::min(L+1,132*ell);
        layout(std::max(8,L/2),degree,5*degree+3);
    }
    std::size_t rounded(std::size_t D) const {return std::bit_ceil(limbs(length(D)));}
    u64 price(std::size_t D) const {
        u64 n=rounded(D);
        int x=int(std::bit_width(n));
        return n*x;
    }
    Vec multiply(Vec x,Vec y) const {
        // Inputs have one half of each vector zero. The coefficient of
        // any limb convolution is below 2^w * 2^w * (x.size()/2) < p^3.
        cyclic_product(x,y);
        R carry=0;
        for(R& z:x) {
            R t=z+carry;
            z=t&mask;
            carry=t>>w;
        }
        if(carry)throw std::logic_error("unexpected product carry");
        return x;
    }
};

struct Node;
struct Edge { Node* child; std::size_t offset; int exponent; };
struct Node {
    std::size_t bits;
    int base;
    std::array<Vec,16> f,g,sel;
    Vec unit,bias,guard;
    std::array<Vec,2> pending;
    std::vector<Edge> edges;
    explicit Node(std::size_t b,int index=0):bits(b),base(index){}
};
struct Stats {
    u64 calls=0,root_cells=0,high_packets=0,split_nodes=0,keys=0,products=0,outputs=0;
};

class Atlas {
    Plan p;
    int m,A,T;
    const u64* w;
    const std::vector<int>& tag;
    const std::vector<int>& third;
    Stats& stats;
    std::vector<std::vector<Node*>> index;
    std::deque<Node> permanent,transient;
    std::vector<u64> prefix;
    std::vector<int> length,degree_before;

    void append(Vec& dst,std::size_t bits,const Vec& src,std::size_t shift) const {
        if(src.empty())return;
        if(dst.empty())dst.resize(p.limbs(bits));
        p.insert(dst,shift,src);
    }
    Node* fetch(u64 u,int i,const Factors& fac) {
        if(u>u64(T) || u*prefix[i]<u64(A))return nullptr;
        u64 top=u*prefix[i];
        bool cached=top<=u64(m);
        if(cached) {
            auto& a=index[top];
            if(a.size()<=std::size_t(i))a.resize(i+1);
            if(a[i])return a[i];
        }
        Node data(p.length(length[i]));
        if(!i) {
            int d=int(u),kind=tag[d]&15,out=third[d]&15;
            data.base=d;
            auto write=[&](Vec& v,R a){
                v.resize(p.limbs(data.bits));
                p.place(v,0,a);
            };
            write(data.f[kind],u32(w[d]));
            write(data.g[kind],w[d]>>32);
            data.sel[out].assign(p.limbs(data.bits),p.mask);
            if(p.beta%p.w)data.sel[out].back()=(R(1)<<(p.beta%p.w))-1;
            write(data.unit,1);
        } else {
            auto [prime,e]=fac[i-1];
            std::size_t step=p.length(length[i-1]);
            for(int j=0;j<=e && u<=u64(T);++j) {
                Node* child=fetch(u,i-1,fac);
                if(child && !child->guard.empty()) {
                    std::size_t x=step*j,y=step*(e-j);
                    for(int a=0;a<16;a++) {
                        append(data.f[a],data.bits,p.scale(child->f[a],j),x);
                        append(data.g[a],data.bits,p.scale(child->g[a],j),x);
                        append(data.sel[a],data.bits,child->sel[a],y);
                    }
                    append(data.unit,data.bits,child->unit,y);
                    data.edges.push_back({child,y,j});
                }
                if(j<e)u*=prime;
            }
        }
        if(!data.unit.empty())p.limits(data.unit,degree_before[i],data.guard,data.bias);
        if(cached) {
            ++stats.keys;
            permanent.push_back(std::move(data));
            return index[top][i]=&permanent.back();
        }
        ++stats.split_nodes;
        transient.push_back(std::move(data));
        return &transient.back();
    }
    template<class Emit>
    void drain(std::deque<Node>& nodes,const Emit& emit) {
        for(auto i=nodes.rbegin();i!=nodes.rend();++i)for(int j=0;j<2;j++) {
            auto& v=i->pending[j];
            if(v.empty())continue;
            if(i->base) {
                emit(i->base,j,p.decode(v));
                ++stats.outputs;
            } else for(Edge e:i->edges) {
                auto& dest=*e.child;
                Vec part=p.slice(v,e.offset,dest.bits);
                p.merge(dest.pending[j],p.scale(part,e.exponent),dest.bias,dest.guard);
            }
        }
        nodes.clear();
    }

public:
    Atlas(u64 n,int m_,int A_,int T_,const u64* w_,
          const std::vector<int>& ftag,const std::vector<int>& ttag,Stats& s,int digits):
          p(n,digits),m(m_),A(A_),T(T_),w(w_),tag(ftag),third(ttag),stats(s),index(m_+1) {p.prepare();}

    template<class Decide,class Emit>
    void apply(const Factors& fac,const Decide& decide,const Emit& emit) {
        prefix.assign(1,1);
        length.assign(1,1);
        degree_before.assign(1,0);
        int h=0;
        for(auto [prime,e]:fac) {
            if(length.back()*(e+1)<=p.cap) {
                prefix.push_back(prefix.back());
                for(int j=0;j<e;j++)prefix.back()*=prime;
                length.push_back(length.back()*(e+1));
                degree_before.push_back(degree_before.back()+e);
                ++h;
            } else break;
        }
        int degree=0;
        for(auto [prime,e]:fac)degree+=e;
        if(degree>p.E)throw std::logic_error("degree exceeds packet layout");
        std::vector<u64> u(1,1);
        std::vector<int> deg(1,0);
        for(int i=h;i<int(fac.size());i++) {
            auto [prime,e]=fac[i];
            std::size_t old=u.size();
            u64 a=1;
            for(int j=1;j<=e;j++) {
                a*=prime;
                for(std::size_t t=0;t<old;t++) {
                    u.push_back(u[t]*a);
                    deg.push_back(deg[t]+j);
                }
            }
        }
        std::vector<Node*> pack;
        std::array<bool,16> active{};
        for(u64 d:u) {
            Node* node=fetch(d,h,fac);
            pack.push_back(node);
            if(node)for(int j=0;j<16;j++)active[j]=active[j] || !node->f[j].empty();
        }
        ++stats.calls;
        stats.root_cells+=u.size()*length.back();
        stats.high_packets+=u.size();
        const std::size_t parts=p.rounded(u.size()*length.back());
        const std::size_t step=p.length(length.back());
        auto encode=[&](int tag,bool right) {
            Vec out(2*parts);
            for(std::size_t i=0;i<u.size();i++) if(pack[i]) {
                const auto& src=right ? pack[i]->g[tag] : pack[i]->f[tag];
                p.insert(out,step*i,p.scale(src,deg[i]));
            }
            return out;
        };
        for(int i=0;i<16;i++) if(active[i]) {
            Vec left=encode(i,false);
            for(int j=0;j<16;j++) if(active[j]) {
                Vec v=p.multiply(left,encode(j,true));
                ++stats.products;
                for(std::size_t k=0;k<u.size();k++) if(pack[k]){
                    Node& dest=*pack[k];
                    std::size_t offset=step*(u.size()-1-k);
                    Vec sub=p.slice(v,offset,step);
                    for(int ct=0;ct<16;ct++) if(!dest.sel[ct].empty()) {
                        int lane=decide(i,j,ct);
                        if(lane<0)continue;
                        Vec z=sub;
                        for(std::size_t b=0;b<z.size();b++)z[b]&=dest.sel[ct][b];
                        p.merge(dest.pending[lane],p.scale(z,p.E-degree+deg[k]),dest.bias,dest.guard);
                    }
                }
            }
        }
        drain(transient,emit);
    }
    template<class Emit>
    void finish(const Emit& emit){drain(permanent,emit);}
};
}
