// Exact contributions with a,b>=A, a*b<=l and third coordinate >m.
// One ranked subset product and both of its transposes on each powerful part.
#pragma once
#include <algorithm>
#include <bit>
#include <cstdint>
#include <utility>
#include <vector>
namespace outer_rank {
using U=std::uint32_t;
using W=std::uint64_t;
constexpr U p=998244353;
inline U add(U a,U b){return a+b>=p?a+b-p:a+b;}
inline U sub(U a,U b){return a>=b?a-b:a+p-b;}
inline U mul(U a,U b){return U(W(a)*b%p);}
using Factors=std::vector<std::pair<int,int>>;

inline std::vector<int> divisors(const Factors& fac){
    std::vector<int> out{1};
    for(auto [q,e]:fac){
        int a=1,size=int(out.size());
        for(int j=1;j<=e;j++){
            a*=q;
            for(int i=0;i<size;i++)out.push_back(a*out[i]);
        }
    }
    return out;
}

inline void compute(int l,int A,const W* weights,const U* high_f,const U* high_g,
                    U sf,U sg,W* mid,std::vector<W>& small,int cap) {
    // O(l) integer indices. Neither full factorizations nor zeta edge lists
    // need be retained. Degree -1 denotes a non-squarefree number.
    std::vector<int> least(l+1),primes,degree(l+1);
    std::vector<unsigned char> powerful(l+1);
    powerful[1]=1;
    for(int x=2;x<=l;++x) {
        if(!least[x]) {
            primes.push_back(x);
            for(int j=x;j<=l;j+=x)if(!least[j])least[j]=x;
        }
        int q=least[x],y=x/q;
        if(y%q)degree[x]=degree[y]<0?-1:degree[y]+1;
        else {
            degree[x]=-1;
            do{y/=q;}while(y%q==0);
            powerful[x]=powerful[y];
        }
    }
    auto factor=[&](int v) {
        Factors fac;
        while(v>1) {
            int q=least[v],e=0;
            do{v/=q;++e;}while(v%q==0);
            fac.emplace_back(q,e);
        }
        return fac;
    };
    auto f=[&](int i){return i<A?0:U(weights[i]);};
    auto g=[&](int i){return i<A?0:U(weights[i]>>32);};
    auto upper_f=[&](int d){return sub(high_f[l+1-d],sf);};
    auto upper_g=[&](int d){return sub(high_g[l+1-d],sg);};
    auto add_output=[&](int t,U val){if(t>=A)mid[t]=(mid[t]+val)%p;};
    small.resize(l+1);
    for(int s=1;s<=l;s++)if(powerful[s]) {
        int lim=l/s;
        auto factors=factor(s);
        std::vector<int> values,index(lim+1,-1);
        for(auto [q,e]:factors)for(int j=q;j<=lim;j+=q)index[j]=-2;
        int top=0;
        for(int r=1;r<=lim;r++) {
            if(index[r]==-2 || degree[r]<0)continue;
            if(degree[r]>cap) {
                int d=s*r;
                for(int i:divisors(factor(d))) {
                    int j=d/i;
                    small[d]=(small[d]+mul(f(i),g(j)))%p;
                    add_output(i,mul(g(j),upper_f(d)));
                    add_output(j,mul(f(i),upper_g(d)));
                }
                continue;
            }
            values.push_back(r);
            top=std::max(top,degree[r]);
        }
        const int stride=top+1,size=int(values.size())*stride;
        for(std::size_t j=0;j<values.size();++j)index[values[j]]=int(j)*stride;
        const int count=int(std::upper_bound(primes.begin(),primes.end(),lim)-primes.begin());
        // An eligible r has every divisor eligible. For each fixed prime,
        // the edges (r/q,r) on squarefree r are disjoint.
        auto edges=[&](bool reverse,const auto& visit) {
            for(int i=0;i<count;++i) {
                int q=primes[reverse?count-1-i:i];
                for(int r=q;r<=lim;r+=q)if(index[r]>=0)visit(index[r/q],index[r]);
            }
        };
        // Rank entries are consecutive 32-bit slots. Only five global
        // tables are needed, because TX and TY replace X,Y after each row.
        std::vector<U> Wf(size),Wg(size);
        for(int r:values) {
            int j=index[r]+degree[r];
            Wf[j]=upper_f(s*r);
            Wg[j]=upper_g(s*r);
        }
        edges(false,[&](int a,int b) {
            for(int i=0;i<stride;i++) {
                Wf[a+i]=sub(Wf[a+i],Wf[b+i]);
                Wg[a+i]=sub(Wg[a+i],Wg[b+i]);
            }
        });
        for(int d:divisors(factors)){
            int e=s/d;
            std::vector<U> X(size),Y(size),Z(size),tx(stride),ty(stride);
            for(int r:values) {
                int i=index[r]+degree[r];
                X[i]=f(d*r);Y[i]=g(e*r);
            }
            edges(false,[&](int a,int b) {
                for(int i=0;i<stride;i++) {
                    X[b+i]=add(X[b+i],X[a+i]);
                    Y[b+i]=add(Y[b+i],Y[a+i]);
                }
            });
            for(int r:values) {
                int t=index[r];
                std::fill(tx.begin(),tx.end(),0);
                std::fill(ty.begin(),ty.end(),0);
                for(int i=0;i<=top;i++)for(int j=0;j<=top-i;j++) {
                    Z[t+i+j]=add(Z[t+i+j],mul(X[t+i],Y[t+j]));
                    tx[i]=add(tx[i],mul(Wf[t+i+j],Y[t+j]));
                    ty[j]=add(ty[j],mul(Wg[t+i+j],X[t+i]));
                }
                std::copy(tx.begin(),tx.end(),X.begin()+t);
                std::copy(ty.begin(),ty.end(),Y.begin()+t);
            }
            edges(true,[&](int a,int b) {
                for(int i=0;i<stride;i++) {
                    Z[b+i]=sub(Z[b+i],Z[a+i]);
                    X[a+i]=add(X[a+i],X[b+i]);
                    Y[a+i]=add(Y[a+i],Y[b+i]);
                }
            });
            for(int r:values){
                int i=index[r]+degree[r];
                small[s*r]=(small[s*r]+Z[i])%p;
                add_output(d*r,X[i]);
                add_output(e*r,Y[i]);
            }
        }
    }
}
}
