// Deterministic legal inputs in Library Checker format.  "many" uses N=1..10000.
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <string>
using u64 = std::uint64_t;
constexpr unsigned mod = 998244353;
u64 state=20261226;
unsigned next_value() {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return 1 + state%(mod-1);
}
char buf[1<<16];
void generate(u64 n) {
    if (n==0 || n>1000000000000ULL) throw std::runtime_error("N out of range");
    u64 m = std::sqrt(double(n));
    while((m+1)*(m+1)<=n) ++m;
    while(m*m>n) --m;
    int d=int(m+n/(m+1));
    std::printf("%llu\n",static_cast<unsigned long long>(n));
    for(int line=0;line<2;++line) {
        char* p=buf;
        for(int i=0;i<d;++i) {
            p=std::to_chars(p,p+10,next_value()).ptr;
            *p++=(i+1==d)?'\n':' ';
            if (buf+sizeof(buf)-p<12 || i+1==d) {
                auto len=std::size_t(p-buf);
                if(std::fwrite(buf,1,len,stdout)!=len) throw std::runtime_error("write failure");
                p=buf;
            }
        }
    }
}
int main(int argc, char** argv) {
    if(argc!=2) throw std::runtime_error("usage: generate N|many");
    std::string arg(argv[1]);
    if(arg=="many") {
        std::puts("10000");
        for(int n=1;n<=10000;++n) generate(n);
    } else {
        std::size_t end;
        u64 n=std::stoull(arg,&end);
        if(end!=arg.size()) throw std::runtime_error("invalid N");
        std::puts("1");
        generate(n);
    }
}
