// Deterministic coverage of every fast decimal length pattern.
#define main astra_command_entry
#include "hybrid.cpp"
#undef main
int main() {
    std::mt19937_64 rng(20261226);
    io::init();io::init3();
#if defined(__AVX512VBMI__) && defined(__AVX512BW__) && defined(__AVX512VL__)
    io::init6();io::prepare_output();
#endif
    unsigned inputs=0,outputs=0;
    for(int k=0;k<729;k++)for(int scenario=0;scenario<5;scenario++) {
        std::string s;std::vector<uint32_t> x(12),y(12);
        int mask=k;
        for(int j=0;j<12;j++) {
            int num=j<6?7+mask%3:9;
            mask/=3;
            uint32_t base=num==7?1000000u:num==8?10000000u:100000000u;
            uint32_t max=std::min(base*10,fast::P);
            x[j]=scenario==0?base:scenario==1?max-1:base+rng()%(max-base);
            if(j>=6 && scenario==3)x[j]=j-6;
            s+=std::to_string(x[j]);
            s+=scenario==4?(j&1?"\r\n":"\t"):" ";
        }
        io::pos=io::dropped=0;io::len=int(s.size());
        io::buf=reinterpret_cast<unsigned char*>(s.data());
        io::fillFields(y.data(),int(y.size()));
        if(x!=y)throw std::runtime_error("input field pack mismatch");
        inputs+=unsigned(y.size());
    }
#if defined(__AVX512VBMI__) && defined(__AVX512BW__) && defined(__AVX512VL__)
    for(int left=0;left<729;left++)for(int right=0;right<729;right++) {
        char text[192],*end=text;
        std::array<uint32_t,16> v{},got{};
        int code=left;
        for(int i=0;i<16;i++) {
            if(i==6)code=right;
            int num=i>=12?9:7+code%3;
            code/=3;
            uint32_t lo=num==7?1000000u:num==8?10000000u:100000000u;
            v[i]=lo+rng()%(std::min(lo*10,fast::P)-lo);
            end=std::to_chars(end,text+sizeof(text),v[i]).ptr;
            *end++=i==15?'\n':' ';
        }
        io::pos=io::dropped=0;io::len=int(end-text);
        io::buf=reinterpret_cast<unsigned char*>(text);
        io::fillFields(got.data(),16);
        if(got!=v)throw std::runtime_error("two-block pattern mismatch");
        inputs+=16;
    }
    for(int m=0;m<64;m++)for(int i=0;i<128;i++) {
        alignas(32) uint32_t v[8]={};
        char buf[64];
        std::string expected;
        for(int j=0;j<6;j++) {
            uint32_t lo=m>>j&1?100000000:10000000,hi=m>>j&1?fast::P:100000000;
            v[j]=i==0?lo:i==1?hi-1:lo+rng()%(hi-lo);
            expected+=std::to_string(v[j])+" ";
        }
        int n=io::six_out(buf,_mm256_load_si256((const __m256i*)v));
        if(std::string(buf,n)!=expected)throw std::runtime_error("output field pack mismatch");
        outputs+=6;
    }
#endif
    std::cout<<"OK input_fields="<<inputs<<" six_output_fields="<<outputs<<"\n";
}
