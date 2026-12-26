// Segmented boundary repair. For long factor lists use ranked subset
// convolution on the squarefree part. The shared K-th digit is extracted
// outside this routine; all its arithmetic takes place modulo P^3.
#pragma once
#include "fold_ring.hpp"
#include "packed_local.hpp"
#include "zeta_kernel.hpp"
#include <memory>
#include <array>
#include <utility>

namespace boundary {
using namespace carry_ring;
using Factors=std::vector<std::pair<int,int>>;

struct Counts {
    u64 integers=0,leaves=0,ranked=0,packed=0,slices=0,updates=0;
    zeta_kernel::Stats atlas;
};
enum class Type { centered, final_band, low_digits };
enum class Selection { adaptive, ranked, packed, packet };

inline int select(Type which,bool true_side,int a,int b,int c) {
    const int z=(a+b+c)&15;
    if(which==Type::centered) {
        const bool approx=(z==0 || z>=8);
        return true_side==approx ? -1 : true_side?0:1;
    }
    if(which==Type::final_band) return (1<=z && z<=4)?0:-1;
    if((c&1) && z==0)return 0;
    if((a&b&1) && z==((c&1)?15:0))return 1;
    return -1;
}

inline std::vector<int> primes_up_to(int m) {
    std::vector<char> mark(m+1);
    std::vector<int> primes;
    for(int p=2;p<=m;p++)if(!mark[p]) {
        primes.push_back(p);
        if(p<=m/p)for(int q=p*p;q<=m;q+=p)mark[q]=1;
    }
    return primes;
}

// Split complete prime powers among the three slots once.
template<class F>
inline void triples(const Factors& fac,int top,const F& callback) {
    auto dfs=[&](auto& self,int i,u64 a,u64 b,u64 c)->void {
        if(a>u64(top) || b>u64(top) || c>u64(top))return;
        if(i==int(fac.size())){callback(int(a),int(b),int(c));return;}
        auto [p,e]=fac[i];
        u64 pow=1;
        for(int j=0;j<e;j++)pow*=p;
        for(int j=0;j<=e;++j) {
            u64 y=b,z=pow*c;
            for(int t=0;t<=e-j;t++) {
                self(self,i+1,a,y,z);
                if(t<e-j){y*=p;z/=p;}
            }
            if(j<e){a*=p;pow/=p;}
        }
    };
    dfs(dfs,0,1,1,1);
}

inline void subset_sum(Vec& v,int q,bool inverse) {
    int width=q+1;
    for(int p=1;p<(1<<q);p*=2)
        for(int mask=0;mask<(1<<q);++mask) if(mask&p) {
            int a=mask*width,b=(mask-p)*width;
            for(int i=0;i<width;i++) v[a+i]=inverse?sub(v[a+i],v[b+i]):add(v[a+i],v[b+i]);
        }
}

template<class Emit>
inline void process(u64 v,u64 n,const Factors& fac,int A,int T,const u64* w,
                    const std::vector<int>& tag,const std::vector<int>& third,
                    Type which,Selection selection,const Emit& emit,Counts& stats) {
    ++stats.integers;
    auto put=[&](int t,int kind,R term){
        if(kind>=0){emit(t,kind,term);++stats.updates;}
    };
    int q=0;
    u64 direct=1,ranked=1;
    for(auto [p,e]:fac) {
        direct*=u64(e+1)*(e+2)/2;
        if(e==1) ++q;
        else ranked*=u64(e+1)*(e+2)/2;
    }
    ranked*=(u64(1)<<q)*(q+1)*(q+1);
    packed_local::Layout layout(n,fac);
    if(selection==Selection::packed ||
       (selection==Selection::adaptive && std::min(direct,ranked)>layout.budget)) {
        ++stats.packed;
        packed_local::compute(layout,fac,A,T,w,tag,[&](int t,int ca,int cb,R term) {
            put(t,select(which,v<=n,ca,cb,third[t]),term);
        });
        return;
    }
    if(selection==Selection::adaptive && direct<=ranked) {
        triples(fac,T,[&](int x,int y,int t){
            ++stats.leaves;
            if(x<A || y<A || t<A)return;
            int kind=select(which,v<=n,tag[x],tag[y],third[t]);
            put(t,kind,u64(u32(w[x]))*(w[y]>>32));
        });
        return;
    }
    ++stats.ranked;
    Factors strong;
    std::vector<u64> divisors(1,1);
    for(auto [p,e]:fac) {
        if(e>1)strong.emplace_back(p,e);
        else {
            int d=int(divisors.size());
            for(int i=0;i<d;++i)divisors.push_back(divisors[i]*p);
        }
    }
    const int size=1<<q,width=q+1;
    triples(strong,T,[&](int a,int b,int c){
        ++stats.slices;
        std::array<Vec,16> f,g;
        auto insert=[&](auto& bits,int mask,u64 i,bool first){
            if(i<u64(A) || i>u64(T))return;
            const int code=tag[i]&15;
            auto &arr=bits[code];
            if(arr.empty())arr.resize(width*size);
            arr[width*mask+std::popcount(unsigned(mask))]=first?u32(w[i]):w[i]>>32;
        };
        for(int i=0;i<size;++i){
            insert(f,i,a*divisors[i],true);
            insert(g,i,b*divisors[i],false);
        }
        for(auto& x:f)if(!x.empty())subset_sum(x,q,false);
        for(auto& y:g)if(!y.empty())subset_sum(y,q,false);
        Vec prod(size*width);
        for(int i=0;i<16;i++) if(!f[i].empty())
            for(int j=0;j<16;j++) if(!g[j].empty()) {
                if(which==Type::low_digits && !(i&1) && !(j&1)) continue;
                std::fill(prod.begin(),prod.end(),0);
                for(int mask=0;mask<size;++mask) {
                    int pos=width*mask;
                    for(int x=0;x<=q;++x) if(f[i][pos+x])
                        for(int y=0;y<=q-x;++y) if(g[j][pos+y])
                            prod[pos+x+y]=add(prod[pos+x+y],mul(f[i][pos+x],g[j][pos+y]));
                }
                subset_sum(prod,q,true);
                for(int mask=0;mask<size;++mask) {
                    R term=prod[mask*width+std::popcount(unsigned(mask))];
                    u64 t=c*divisors[size-1-mask];
                    if(term && t>=u64(A) && t<=u64(T))
                        put(int(t),select(which,v<=n,i,j,third[t]),term);
                }
            }
    });
}

template<class Valid,class Emit>
inline void interval(u64 n,u64 lo,u64 hi,int m,int A,int T,const u64* w,
                     const std::vector<int>& tag,const std::vector<int>& third,
                     const std::vector<int>& primes,Type which,
                     Selection selection,const Valid& valid,const Emit& emit,Counts& stats) {
    const int digits=which==Type::low_digits?3:1;
    const zeta_kernel::Plan plan(n,digits);
    const int chunk=std::max(1,m/plan.ell);
    const bool near=int(std::bit_width(hi))+32*plan.ell>=plan.L;
    std::unique_ptr<zeta_kernel::Atlas> atlas;
    // Low-digit corrections have no even/even products. For this type
    // one odd representative recovers all parity information from the sum.
    auto publish=[&](int t,int code,R term){
        int a=which==Type::low_digits?1:0;
        int kind=select(which,code<16,a,(code-a)&15,third[t]);
        if(kind>=0){emit(t,kind,term);++stats.updates;}
    };
    for(u64 first=lo;first<=hi;first+=chunk) {
        int len=int(std::min<u64>(chunk,hi-first+1));
        std::vector<u64> rem(len);
        std::vector<Factors> fac(len);
        for(int j=0;j<len;j++)rem[j]=first+j;
        for(int p:primes) {
            if(u64(p)*p>hi)break;
            for(int j=int((p-first%p)%p);j<len;j+=p) {
                int e=0;
                do{rem[j]/=p;++e;}while(rem[j]%p==0);
                fac[j].emplace_back(p,e);
            }
        }
        for(int j=0;j<len;j++){
            if(rem[j]>u64(T) || !valid(first+j))continue;
            if(rem[j]>1)fac[j].emplace_back(int(rem[j]),1);
            int axes=0;
            u64 strong=1,direct=1,assignments=1;
            for(auto [p,e]:fac[j]) {
                direct*=u64(e+1)*(e+2)/2;
                if(e==1)++axes;
                else {
                    for(int i=0;i<e;++i)strong*=p;
                    assignments*=u64(e+1)*(e+2)/2;
                }
            }
            const u64 ranked=assignments*(u64(1)<<axes)*(axes+1)*(axes+1);
            const bool normal=near && strong<=plan.strong_limit && axes<=plan.E;
            if(selection==Selection::packet || (selection==Selection::adaptive &&
                    normal && std::min(direct,ranked)>plan.estimate(axes,assignments))) {
                if(!atlas)atlas=std::make_unique<zeta_kernel::Atlas>(plan,m,A,T,w,tag,stats.atlas);
                ++stats.integers;
                Factors powers;
                std::vector<int> list;
                for(auto [p,e]:fac[j]) {
                    if(e==1)list.push_back(p);
                    else powers.emplace_back(p,e);
                }
                atlas->begin(list);
                triples(powers,T,[&](int a,int b,int c){
                    atlas->apply(a,b,c,first+j<=n,which==Type::low_digits,publish);
                });
            } else process(first+j,n,fac[j],A,T,w,tag,third,which,selection,emit,stats);
        }
    }
    if(atlas)atlas->finish(publish);
}
}
