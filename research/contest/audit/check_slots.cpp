// Read independently constructed arbitrary-precision slot tests.
#define ASTRA_NO_MAIN
#ifdef CHECK_R6P1
#include "../release/r6p1/AstraHybrid.cpp"
#else
#include "../release/r6p2/AstraHybrid.cpp"
#endif
namespace io { void emit(const uint32_t*,int,bool){ throw std::logic_error("no output expected"); } }
namespace test {
using U=std::uint32_t;
using R=__uint128_t;
using Vec=zeta_kernel::Vec;
void check(std::ifstream& stream) {
    static_assert(std::endian::native==std::endian::little);
    auto read=[&](std::size_t count) {
        Vec x(count);
        stream.read(reinterpret_cast<char*>(x.data()),std::streamsize(4*count));
        return x;
    };
    unsigned runs=read(1).at(0);
    std::uint64_t slots=0,words=0;
    for(unsigned k=0;k<runs;k++) {
        Vec h=read(7);
        int L=int(h[0]),q=int(h[1]),i=int(h[2]);
        zeta_kernel::Plan p(1ULL<<(L-1),q);
        p.prepare();
        std::size_t count=p.limbs(p.width(i));
        if(p.w!=int(h[3]) || p.depth!=int(h[4]) || p.beta!=int(h[5]) || count!=h[6])
            throw std::logic_error("layout mismatch");
        Vec unit=read(count),x=read(count),y=read(count),guard,bias;
        p.limits(unit,i,guard,bias);
        Vec sum=x;
        p.merge(sum,y,bias,guard);
        if(sum!=read(count))throw std::runtime_error("slot merge");
        Vec difference=p.scale(unit,p.depth-i);
        p.add_word(difference,y);
        p.subtract(difference,x);
        if(difference!=read(count))throw std::runtime_error("signed reverse");
        if(p.scale(x,i?1:0)!=read(count))throw std::runtime_error("scale exceeded child");
        Vec a=read(count),b=read(count),want=read(count);
        if(p.root_product(a,b,i)!=want)throw std::runtime_error("low product");
        if(i) {
            auto half=p.width(i-1);
            Vec u=p.slice(x,0,half),v=p.slice(x,half,half),both(count);
            p.insert(both,0,u);p.insert(both,half,v);
            if(x!=both)throw std::runtime_error("unaligned merge");
        }
        Vec leaf=read(p.limbs(p.beta)),expect=read(3);
        R value=expect[0]+(R(expect[1])<<32)+(R(expect[2])<<64);
        if(p.decode(leaf)!=value)throw std::runtime_error("leaf decode");
        slots+=1ULL<<i;
        words+=count;
    }
    if(stream.peek()!=std::char_traits<char>::eof())throw std::runtime_error("trailing generated data");
    std::cout<<"OK boxes="<<runs<<" slots="<<slots<<" words_per_channel="<<words<<'\n';
}
}
int main(int argc,char** argv) {
    if(argc!=2)throw std::invalid_argument("pass the binary fixture path");
    std::ifstream f(argv[1],std::ios::binary);
    f.exceptions(std::ios::failbit|std::ios::badbit);
    test::check(f);
}
