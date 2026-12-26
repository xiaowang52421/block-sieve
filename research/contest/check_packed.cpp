#include "repair.hpp"
#include <iostream>
#include <random>
#include <stdexcept>

int main() {
    using namespace carry_ring;
    std::mt19937_64 rng(20261226);
    u64 count=0;
    for(int h=0;h<=12;h++){
        int n=1<<h;
        for(int bits:{8,13,20}) {
            Vec a(n),b(n),z(2*n),scratch(4*n),want(2*n);
            for(R& x:a)x=rng()%((1ULL<<bits)-1);
            for(R& x:b)x=rng()%((1ULL<<bits)-1);
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)want[i+j]+=a[i]*b[j];
            R carry=0;
            for(R& x:want) {
                R u=carry+x;
                x=u&((R(1)<<bits)-1);
                carry=u>>bits;
            }
            packed_local::multiply(a,b,z,scratch,bits);
            if(z!=want)throw std::runtime_error("Karatsuba mismatch");
            ++count;
        }
    }
    auto primes=boundary::primes_up_to(4096);
    boundary::Counts stats{};
    int data=0;
    for(int v:{1,2,4,6,8,9,10,12,15,16,18,24,25,27,30,32,36,42,60,72,90,105,120,210,420}){
        boundary::Factors factors;
        int u=v;
        for(int p:primes) if(u%p==0){
            int e=0;
            while(u%p==0){u/=p;++e;}
            factors.emplace_back(p,e);
        }
        for(int i=0;i<3;i++) {
            int m=i==0?v:int(std::sqrt(double(v)))+3;
            if(m<1)throw std::logic_error("invalid test");
            std::vector<int> tag(m+1),ct(m+1);
            std::vector<u64> w(m+1);
            for(int j=1;j<=m;j++){
                w[j]=i ? (rng()%P)+((rng()%P)<<32):(P-1)+(u64(P-1)<<32);
                tag[j]=i==1?0:rng()%16;
                ct[j]=i==1?0:-int(rng()%16);
            }
            for(auto kind:{boundary::Type::centered,boundary::Type::final_band,boundary::Type::low_digits}) {
                auto run=[&](auto policy) {
                    Vec z(2*(m+1));
                    auto put=[&](int t,int row,R a) {auto& g=z[t+row*(m+1)];g=add(g,a);};
                    boundary::process(v,i%2?v:v-1,factors,1,m,w.data(),tag,ct,kind,policy,put,stats);
                    return z;
                };
                auto a=run(boundary::Selection::adaptive),b=run(boundary::Selection::packed);
                auto c=run(boundary::Selection::ranked);
                if(a!=b || a!=c)throw std::runtime_error("local product mismatch");
                ++data;
            }
        }
    }
    std::cout<<"OK Karatsuba="<<count<<" local_comparisons="<<data
             <<" packed="<<stats.packed<<" ranked="<<stats.ranked<<" DFS="<<stats.leaves<<"\n";
}
