#include "repair.hpp"
#include "packet_area.hpp"
#include <cmath>
#include <iostream>
#include <random>
#include <stdexcept>
using namespace carry_ring;

int main(){
    std::mt19937_64 rng(20261226);
    u64 operations=0;
    for(int L=2;L<=40;L+=2)for(int q:{1,3}) {
        area::Plan p(1ULL<<(L-1),q);
        p.prepare();
        int size=p.cap;
        std::size_t length=p.limbs(p.length(size));
        Vec x(length),bias,guard,ones(length);
        std::vector<R> plain(size);
        for(int i=0;i<size;i++)p.place(ones,i*p.beta,1);
        p.limits(ones,0,guard,bias);
        auto caps=p.scale(ones,5*p.E+3);
        for(int k=0;k<16;k++){
            Vec y(length);
            for(int i=0;i<size;i++) {
                R v=k<5?power[q]-1:1+((R(rng())<<64)+rng())%(power[q]-1);
                p.place(y,i*p.beta,v);
                if(k&1)plain[i]=sub(plain[i],v)%power[q];
                else plain[i]=add(plain[i],v)%power[q];
            }
            y=p.scale(y,p.E);
            if(k&1) {
                auto neg=caps;
                p.subtract(neg,y);
                y.swap(neg);
            }
            p.merge(x,y,bias,guard);
            for(int i=0;i<size;i++) {
                Vec lane=p.slice(x,i*p.beta,p.beta);
                if(p.decode(lane)!=plain[i]) throw std::runtime_error("packed modular merge failed");
                ++operations;
            }
        }
    }
    std::cout<<"packed lane additions="<<operations<<std::endl;

    boundary::Counts a,b;
    int tests=0;
    for(int m:{4,7,9,16,22}) {
        auto primes=boundary::primes_up_to(m);
        u64 n=u64(m)*m;
        int lo=(m==22?m*m-8:int(n)-m);
        std::vector<u64> w(m+1);
        std::vector<int> tag(m+1),c(m+1);
        for(int t=1;t<=m;t++) {
            w[t]=(rng()%P)+((rng()%P)<<32);
            tag[t]=int(rng()%16);
            c[t]=-int(rng()%16);
        }
        for(auto mode:{boundary::Type::centered,boundary::Type::low_digits,boundary::Type::final_band}) {
            auto eval=[&](boundary::Selection select,boundary::Counts& stats) {
                Vec ans(2*(m+1));
                auto put=[&](int t,int kind,R x){
                    R& y=ans[t+kind*(m+1)];
                    y=add(y,x)%(mode==boundary::Type::low_digits?MOD:R(P));
                };
                boundary::interval(n,lo,n+2,m,1,m,w.data(),tag,c,primes,mode,select,
                    [](u64){return true;},put,stats);
                return ans;
            };
            auto x=eval(boundary::Selection::adaptive,a),y=eval(boundary::Selection::packet,b);
            if(x!=y)throw std::runtime_error("packet path mismatch at n="+std::to_string(n));
            ++tests;
        }
    }
    auto c=b.atlas;
    if(!c.calls || !c.split_nodes || !c.outputs || c.high_packets==c.root_cells)
        throw std::runtime_error("incomplete packet coverage");
    std::cout<<"OK windows="<<tests<<" calls="<<c.calls<<" cells="<<c.root_cells
             <<" high="<<c.high_packets<<" split="<<c.split_nodes<<" keys="<<c.keys
             <<" products="<<c.products<<" outputs="<<c.outputs<<std::endl;

    // Use the maximum word-scale plan even on small boxes so that multiple
    // low axes, repeated primes and shared persistent rows are really used.
    for(int digits: {1,3}) {
        const int m=64;
        std::vector<u64> w(m+1); std::vector<int> tag(m+1),ct(m+1);
        for(int i=1;i<=m;++i) {
            w[i]=u64(P-1)+(u64(P-1)<<32);
            tag[i]=i&1;ct[i]=(i*5)&15;
        }
        area::Stats st{};
        area::Atlas atlas(1000000000000ULL,m,2,58,w.data(),tag,ct,st,digits);
        Vec want(m+1),got(m+1);
        auto decide=[](int x,int y,int z){return ((x+y+z)&3)==1?0:-1;};
        auto emit=[&](int t,int kind,R value) {
            if(kind!=0)throw std::runtime_error("wrong mask");
            got[t]=(got[t]+value)%power[digits];
        };
        for(int number:{6,8,12,18,30,36,60,70,120,210,420,840}) {
            boundary::Factors factors;
            int v=number;
            for(int p=2;p<=v;p++)if(v%p==0) {
                int e=0;while(v%p==0){v/=p;e++;}
                factors.emplace_back(p,e);
            }
            atlas.apply(factors,decide,emit);
            for(int x=2;x<=58;x++)for(int y=2;y<=58;y++) if(number%(x*y)==0) {
                int t=number/x/y;
                if(t>=2 && t<=58 && decide(tag[x],tag[y],ct[t])==0)
                    want[t]=(want[t]+R(P-1)*(P-1))%power[digits];
            }
        }
        atlas.finish(emit);
        if(want!=got || !st.keys || !st.split_nodes)throw std::logic_error("wide scale fixture failed");
        std::cout<<"high precision grouped digits="<<digits<<" calls="<<st.calls<<" active="<<st.keys
                 <<" split="<<st.split_nodes<<" products="<<st.products<<std::endl;
    }
}
