#include "fold_ring.hpp"
#include <iostream>
#include <random>

using namespace carry_ring;
R slow_mul(R a,R b) {
    R out=0;
    while(b){
        if(b&1)out=add(out,a);
        b>>=1;
        a=add(a,a);
    }
    return out;
}
int main() {
    std::mt19937_64 rng(20261226);
    auto random=[&](){return ((R(rng())<<64)+rng())%MOD;};
    for(int i=0;i<50000;++i){
        R a=i?random():MOD-1,b=i?random():MOD-1;
        if(mul(a,b)!=slow_mul(a,b))throw std::runtime_error("lifted product mismatch");
    }
    int count=0;
    for(int i=0;i<12;++i) {
        int n=1<<i;
        for(int j=0;j<4;j++) {
            int u=j==0?n:1+rng()%n,v=j==0?n:1+rng()%n;
            Vec x(u),y(v),want(u+v-1);
            for(auto& z:x)z=j==2?MOD-1:random();
            for(auto& z:y)z=j==2?MOD-1:random();
            for(int a=0;a<u;a++)for(int b=0;b<v;b++)
                want[a+b]=add(want[a+b],mul(x[a],y[b]));
            auto got=product(x,y);
            if(got!=want)throw std::runtime_error("ordinary product mismatch");
            ++count;
        }
    }
    std::cout<<"OK lifted coefficient products=50000 polynomial products="<<count<<'\n';
}
