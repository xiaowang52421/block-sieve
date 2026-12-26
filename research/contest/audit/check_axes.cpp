// Exercise exact arithmetic from the frozen R6 on selected real full-size
// boundary values. The comparison enumerates divisors without decomposition
// into prime axes and tests the full integer labels, not their low digits.
#include "oracle.hpp"
#define ASTRA_NO_MAIN
#if !defined(CHECK_R6) && !defined(CHECK_R6P1)
#include "../release/r6p2/AstraHybrid.cpp"
#elif defined(CHECK_R6P1)
#include "../release/r6p1/AstraHybrid.cpp"
#else
#include "../release/r6/AstraHybrid.cpp"
#endif
namespace io {void emit(const uint32_t*,int,bool){throw std::logic_error("unexpected output call");}}

namespace stress {
using namespace carry_ring;

void run(u64 n,u64 v,int distance,int synthetic) {
    const int m=oracle::root(n),L=std::bit_width(n);
    int S=int(std::bit_ceil(unsigned((m+15)/16)));
    int extra=std::bit_width(unsigned(16*L-1));
    int bits=extra+std::countr_zero(unsigned(S));
    const auto upper=folded_band::label_floor(n,bits);
    if(!synthetic && !(v<=(n>>(16*distance)) &&
          R(v)*(R(S)<<(16*distance))>R(n)*(S-4)))throw std::logic_error("outside phase window");
    std::vector<int> divisors;
    for(u64 i=1;i<=u64(m);i++)if(v%i==0)divisors.push_back(int(i));
    auto primes=boundary::primes_up_to(m);
    u64 z=v;
    std::vector<int> factors;
    int unique=0;
    for(int p:primes)if(z%p==0) {
        int count=0;
        while(z%p==0) {z/=p;count++;}
        factors.push_back(p);
        if(count==1)unique++;
    }
    if(z!=1)throw std::logic_error("expected smooth test value");
    std::vector<int> tag(m+1),third(m+1);
    std::vector<u64> masses(m+1);
    std::mt19937_64 rng(20261226);
    for(int i:divisors) {
        std::int64_t raw=0;
        int a=i;
        for(int p:factors)while(a%p==0) {
            raw+=folded_band::label_floor(p,bits);
            a/=p;
        }
        if(a!=1)throw std::logic_error("incomplete support");
        tag[i]=synthetic==2?i&15:synthetic?1:folded_band::ceil_pow2(raw+2*L,extra);
        third[i]=synthetic==2?-(1+(i%2==0)):synthetic?-2:folded_band::ceil_pow2(raw-upper+6*L,extra);
        u64 f=i%3==0?rng()%P:P-1,g=i%5==0?rng()%P:P-1;
        masses[i]=f+(g<<32);
    }
    Vec expected(2*(m+1));
    u64 triples=0,accepted[2]{};
    R modulus=distance?MOD:R(P);
    for(int x:divisors)for(int y:divisors)if((v/x)%y==0) {
        auto t=v/x/y;
        if(t>u64(m))continue;
        ++triples;
        int sign=tag[x]+tag[y]+third[t]+(synthetic?0:16*S*distance);
        if(synthetic==2)sign=((sign+8)&15)-8;
        int row=-1;
        if(distance) {
            if((third[t]&1) && !sign)row=0;
            if((tag[x]&tag[y]&1) && sign==-(third[t]&1))row=1;
        } else if(sign>0)row=0;
        if(row>=0) {
            ++accepted[row];
            auto& entry=expected[2*t+row];
            entry=(entry+R(u32(masses[x]))*(masses[y]>>32))%modulus;
        }
    }
    if(!accepted[0] && !accepted[1])throw std::logic_error("vacuous example");
    std::cout<<"n="<<n<<" v="<<v<<" rank="<<unique<<" q="<<(distance?3:1)
             <<" synthetic="<<synthetic<<" m="<<m<<" support="<<divisors.size()
             <<" triples="<<triples<<" row0="<<accepted[0]<<" row1="<<accepted[1]<<std::endl;
    for(auto choose:{boundary::Selection::adaptive,boundary::Selection::packet}) {
        Vec got(2*(m+1));
        auto emit=[&](int t,int row,R term){
            auto& entry=got[2*t+row];
            entry=(entry+term)%modulus;
        };
        boundary::Counts counters;
        auto kind=distance?boundary::Type::low_digits:boundary::Type::final_band;
        boundary::interval(n,v,v,m,1,m,masses.data(),tag,third,primes,kind,choose,
                           [](u64){return true;},emit,counters);
        if(got!=expected)throw std::runtime_error("large local contraction failed");
        if(choose==boundary::Selection::packet) {
            const auto& s=counters.atlas;
            if(s.calls!=1 || !s.products)throw std::logic_error("unexercised kernel");
            std::cout<<"OK cells="<<s.root_cells<<" groups="<<s.high_packets
                     <<" assignments="<<s.assignments<<" products="<<s.products
                     <<" low="<<s.low_axes<<" high="<<s.high_axes<<" subtractions="
                     <<s.high_subtractions<<" outputs="<<s.outputs<<std::endl;
        }
    }
}
}

int main(int argc,char** argv) {
    if(argc>2)throw std::invalid_argument("one optional case number expected");
    int job=argc==2?std::stoi(argv[1]):0;
    if(job<0 || job>6)throw std::invalid_argument("wrong case number");
    if(!job || job==1)stress::run(549755813888ULL,549755813888ULL,0,false);
    if(!job || job==2)stress::run(635703883840ULL,9699690ULL,1,false);
    if(!job || job==3)stress::run(976923677730ULL,976923677730ULL,1,true);
    if(!job || job==4)stress::run(976923677730ULL,976923677730ULL,0,false);
    if(!job || job==5)stress::run(963761198400ULL,963761198400ULL,0,false);
#ifndef CHECK_R6
    if(!job || job==6)stress::run(976923677730ULL,976923677730ULL,1,2);
#else
    if(job==6)throw std::invalid_argument("use -DCHECK_R6P1 for the synthetic fully colored p^3 test");
#endif
}
