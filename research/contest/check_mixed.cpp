// Two separate checks of the packed-coefficient / high-zeta contraction.
// The oracle uses only divisibility and ordinary multiplication, never zeta.
#include "repair.hpp"
#include <cmath>
#include <iostream>
#include <random>
#include <stdexcept>

using namespace carry_ring;

int main(){
    std::mt19937_64 rng(260126);
    u64 compared=0,products=0,subtractions=0,joins=0,hits=0,windows=0,triples=0;
    const std::vector<int> samples{1,2,4,6,10,12,18,30,36,60,72,105,210,420,840,1155,2310,
                                  4620,6930,9240,15015,30030,60060,510510};
    auto each=[&](int v,int A,int T,const auto& use) {
        for(int x=A;x<=T;x++)if(v%x==0) {
            int d=v/x;
            for(int y=A;y<=T;y++)if(d%y==0 && d/y>=A && d/y<=T) {
                use(x,y,d/y);
                ++triples;
            }
        }
    };
    for(int digits:{1,3})for(int cap:{1,2,4,8}) {
        const int m=103,A=cap&1?1:2,T=97;
        std::vector<u64> w(m+1);
        std::vector<int> tag(m+1);
        for(int i=1;i<=m;i++) {
            u64 x=i%3==0?rng()%P:P-1;
            u64 y=i%4==0?rng()%P:P-1;
            w[i]=x+(y<<32);
            tag[i]=int(rng()%3)-1;
        }
        zeta_kernel::Plan plan(1000000000000ULL,digits);
        plan.cap=cap;
        zeta_kernel::Stats s;
        zeta_kernel::Atlas atlas(plan,m,A,T,w.data(),tag,s);
        Vec got((m+1)*32),want(got.size());
        auto receive=[&](int t,int channel,R v){
            R& a=got[32*t+channel];
            a=(a+v)%power[digits];
        };
        for(int v:samples) {
            int strong=1,r=v;
            std::vector<int> primes;
            for(int d=2;d<=r;d++)if(r%d==0) {
                int p=1;
                do{r/=d;p*=d;}while(r%d==0);
                if(p==d)primes.push_back(d);
                else strong*=p;
            }
            bool positive=(v<=420),odd_only=(v%7==0);
            atlas.begin(primes);
            for(int a=1;a<=std::min(strong,T);a++)if(strong%a==0) {
                for(int b=1;b<=std::min(strong/a,T);b++)if(strong/a%b==0) {
                    int c=strong/a/b;
                    if(c<=T)atlas.apply(a,b,c,positive,odd_only,receive);
                }
            }
            each(v,A,T,[&](int x,int y,int t) {
                if(odd_only && !((tag[x]|tag[y])&1))return;
                int col=((tag[x]+tag[y])&15)+(positive?0:16);
                R& a=want[32*t+col];
                a=(a+u64(u32(w[x]))*(w[y]>>32))%power[digits];
            });
        }
        atlas.finish(receive);
        if(got!=want) {
            auto i=std::mismatch(got.begin(),got.end(),want.begin()).first-got.begin();
            std::cerr<<"digits="<<digits<<" cap="<<cap<<" t="<<i/32<<" channel="<<i%32<<'\n';
            throw std::logic_error("hybrid transform mismatch");
        }
        if(!s.hits || !s.split_nodes || !s.high_axes || !s.high_subtractions || (cap>1 && !s.low_axes))
            throw std::logic_error("hybrid coverage");
        products+=s.products;subtractions+=s.high_subtractions;joins+=s.low_axes;hits+=s.hits;
        compared+=got.size();
        std::cout<<"digits="<<digits<<" cap="<<cap<<" cached="<<s.keys<<" hits="<<s.hits
                 <<" split="<<s.split_nodes<<" groups="<<s.high_packets<<" products="<<s.products
                 <<" low="<<s.low_axes<<" high="<<s.high_axes<<" sub="<<s.high_subtractions<<'\n';
    }
    for(int n:{210,2310,30030,60060,510510}) {
        int m=int(std::sqrt(double(n))),A=1,T=m;
        std::vector<int> tag(m+1),third(m+1);
        std::vector<u64> w(m+1);
        for(int i=1;i<=m;i++) {
            w[i]=(rng()%P)+((rng()%P)<<32);
            tag[i]=int(rng()%16);
            third[i]=int(rng()%16)-16;
        }
        auto primes=boundary::primes_up_to(m);
        for(auto mode: {boundary::Type::low_digits,boundary::Type::centered,boundary::Type::final_band}) {
            R mod=mode==boundary::Type::low_digits?MOD:R(P);
            Vec got(2*(m+1)),want(got.size());
            boundary::Counts counts;
            auto receive=[&](int t,int kind,R v){
                auto& a=got[2*t+kind];a=(a+v)%mod;
            };
            boundary::interval(n,n-2,n+2,m,A,T,w.data(),tag,third,primes,mode,
                    boundary::Selection::packet,[](u64){return true;},receive,counts);
            for(int v=n-2;v<=n+2;v++)each(v,A,T,[&](int x,int y,int t) {
                int z=(tag[x]+tag[y]+third[t])&15;
                int lane=-1;
                switch(mode) {
                case boundary::Type::low_digits:
                    if((third[t]&1) && z==0)lane=0;
                    else if((tag[x]&tag[y]&1) && z==((third[t]&1)?15:0))lane=1;
                    break;
                case boundary::Type::final_band:
                    if(z>=1 && z<=4)lane=0;
                    break;
                case boundary::Type::centered:
                    if(v<=n && z>=1 && z<=7)lane=0;
                    if(v>n && (z==0 || z>=8))lane=1;
                    break;
                }
                if(lane<0)return;
                auto& a=want[2*t+lane];
                a=(a+u64(u32(w[x]))*(w[y]>>32))%mod;
            });
            if(got!=want || !counts.atlas.calls)throw std::logic_error("interval contraction");
            ++windows;
            compared+=got.size();
        }
    }
    std::cout<<"OK comparisons="<<compared<<" windows="<<windows<<" triples="<<triples
             <<" products="<<products<<" subtractions="<<subtractions<<" joins="
             <<joins<<" hits="<<hits<<'\n';
}
