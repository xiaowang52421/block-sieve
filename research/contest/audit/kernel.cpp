// The Python runner prepares checked.inc from the user's local V7.
#include <bits/stdc++.h>
#define fast v7
#include "checked.inc"
#undef fast
#define ASTRA_NO_MAIN
#include "release/r6p2/AstraHybrid.cpp"

using U=std::uint32_t;
using N=std::uint64_t;
namespace io {
static U* target;
static int written;
void emit(const U* h,int end,bool) {
    std::copy_n(h+1,end-1,target+written+1);
    written+=end-1;
}
}

template<class Lo,class Hi>
void feed(Lo* lo,Hi* hi,int m,int d,const std::vector<U>& f,const std::vector<U>& g){
    std::copy_n(f.data(),m+1,lo->f);
    std::copy_n(g.data(),m+1,lo->g);
    std::copy_n(f.data()+m+1,d-m,hi->f+1);
    std::copy_n(g.data()+m+1,d-m,hi->g+1);
}

void job(N n,int rounds,const std::string& output_dir){
    int m=fast::isqrt64(n),d=m+n/(m+1);
    std::vector<U> f(d+1),g(d+1),ref(d+1),cur(d+1);
    N state=20261226;
    auto next=[&](){
        state^=state<<13;state^=state>>7;state^=state<<17;
        return 1+state%(fast::P-1);
    };
    for(int i=1;i<=d;i++)f[i]=next();
    for(int i=1;i<=d;i++)g[i]=next();
    alignas(64) static U tile[std::max(fast::B,v7::B)+1];
    const char* names[]{"v7","r6p2","outer_only"};
    for(int pass=0;pass<=rounds;++pass)for(int j=0;j<3;++j) {
        int mode=(std::max(0,pass-1)+j)%3;
        io::target=cur.data();
        io::written=0;
        if(mode==0)feed(::new(&v7::shared.lo)v7::Large,::new(&v7::scratch.hi)v7::Large,m,d,f,g);
        else feed(::new(&fast::shared.lo)fast::Large,::new(&fast::scratch.hi)fast::Large,m,d,f,g);
        fast::Options opt{};
        if(mode==2)opt.threshold=m+1;
        auto start=std::chrono::steady_clock::now();
        if(mode==0)v7::solve(n,tile);
        else fast::solve(n,tile,opt);
        auto elapsed=std::chrono::steady_clock::now()-start;
        if(io::written!=d)throw std::runtime_error("kernel length");
        if(!pass && !j) {
            ref=cur;
            std::ofstream stream(output_dir+"/"+std::to_string(n)+".txt",std::ios::binary);
            stream.exceptions(std::ios::badbit|std::ios::failbit);
            for(int i=1;i<=d;i++)stream<<ref[i]<<(i==d?'\n':' ');
            stream.close();
        } else if(ref!=cur)throw std::runtime_error("kernel mismatch");
        if(pass)std::cout<<n<<' '<<d<<' '<<names[mode]<<' '<<pass<<' '
                         <<std::chrono::duration_cast<std::chrono::nanoseconds>(elapsed).count()<<'\n';
    }
}

int main(int argc,char** argv) {
    if(argc!=3)throw std::invalid_argument("expected rounds and output directory");
    int rounds=std::stoi(argv[1]);
    if(rounds<3 || rounds%3)throw std::invalid_argument("unbalanced timing order");
    for(auto n:{10000000000ULL,100000000000ULL,458162758193ULL,594000000000ULL,
                799999999999ULL,999999999989ULL,1000000000000ULL})
        job(n,rounds,argv[2]);
}
