#define ASTRA_NO_MAIN
#define HYBRID_PROFILE
#include "hybrid.cpp"
#define BLOCKCONV_LIBRARY
#include "blockconv.cpp"
#include <random>
#include <iostream>

namespace io {
static vector<uint32_t> received;
void emit(const uint32_t* x,int bound,bool) {received.insert(received.end(),x+1,x+bound);}
}

using fast::u32;
using fast::u64;
using fast::P;

vector<u32> execute(u64 n,const vector<blockconv::Pair>& in,fast::Options opt) {
    int m=fast::isqrt64(n),d=m+n/(m+1);
    auto* lo=::new (&fast::shared.lo) fast::Large;
    auto* hi=::new (&fast::scratch.hi) fast::Large;
    for(int i=0;i<=m;i++) {lo->f[i]=in[i].f;lo->g[i]=in[i].g;}
    for(int i=m+1;i<=d;i++) {hi->f[i-m]=in[i].f;hi->g[i-m]=in[i].g;}
    alignas(64) static u32 buf[fast::B+1];
    io::received.clear();
    io::received.push_back(0);
    fast::solve(n,buf,opt);
    return io::received;
}

vector<u32> direct(u64 n,const vector<blockconv::Pair>& in){
    int m=fast::isqrt64(n),d=m+n/(m+1);
    vector<u32> res(d+1);
    for(int i=1;i<=d;i++) {
        u64 val=i<=m?i:n/(d+1-i);
        int r=fast::isqrt64(val);
        __uint128_t sum=0;
        for(int x=1;x<=r;x++){
            u64 q=val/x;
            int idx=q<=u64(m)?q:d+1-n/q;
            u32 fx=blockconv::sub(in[x].f,in[x-1].f);
            u32 gx=blockconv::sub(in[x].g,in[x-1].g);
            sum+=u64(fx)*in[idx].g+u64(gx)*in[idx].f;
        }
        res[i]=blockconv::sub(sum%P,u64(in[r].f)*in[r].g%P);
    }
    return res;
}

int main(int argc,char** argv){
    bool full=argc==2 && string(argv[1])=="--large";
    mt19937_64 rng(20261226);
    u64 cases=0,cells=0,checks=0,ranked=0,packed=0,atlas=0,aliases=0,skip=0,matched=0,maxn=0;
    array<int,4> modes{};
    auto test=[&](u64 n,int data,int extra,bool log) {
        int m=fast::isqrt64(n),d=m+n/(m+1);
        int h=0;
        while (u64(h+1)*(h+1)*(h+1)<=n)++h;
        vector<blockconv::Pair> in(d+1);
        int ix=1+rng()%d,iy=1+rng()%d;
        for(int i=1;i<=d;i++) {
            switch(data) {
            case 0: in[i]={u32(rng()%P),u32(rng()%P)}; break;
            case 1: in[i]={P-u32(i),P-u32(i)}; break;
            case 2: in[i]={u32(i&1?P-1:0),u32(i&1?0:P-1)}; break;
            case 3: in[i]={u32(i>=ix),u32(i>=iy)}; break;
            case 4: in[i]={u32((i<=m?u64(i):n/(d+1-i))%P),1}; break;
            case 5: in[i]={0,u32(rng()%P)}; break;
            default: throw logic_error("input pattern");
            }
        }
        auto want=n<=10000000?direct(n,in):blockconv::convolve(n,in);
        auto verify=[&](fast::Options opt,bool show) {
            auto got=execute(n,in,opt);
            if(got.size()!=want.size())throw runtime_error("wrong output length");
            if(got!=want) {
                int j=int(mismatch(got.begin(),got.end(),want.begin()).first-got.begin());
                cerr<<"n="<<n<<" data="<<data<<" threshold="<<opt.threshold
                    <<" path="<<int(opt.path)<<" index="<<j<<" got="<<got[j]
                    <<" expected="<<want[j]<<endl;
                throw runtime_error("output mismatch");
            }
            const auto& p=fast::prof;
            ++modes[p.plan];
            aliases+=p.bands.aliases;
            ranked+=p.bands.repairs.ranked;
            packed+=p.bands.repairs.packed;
            atlas+=p.bands.repairs.atlas.calls;
            if(p.inside<p.bulk+p.jumps)throw logic_error("candidate overcount");
            skip+=p.inside-p.bulk-p.jumps;
            matched+=p.matched;
            if(show) cout<<"profile "<<n<<" A "<<p.threshold<<" T "<<p.top<<" ntt "<<p.ntt
                         <<" width "<<p.width<<" outer "<<p.outer<<" shared "<<p.matched
                         <<" inner "<<p.inside<<" bulk "<<p.bulk<<" residual "<<p.jumps
                         <<" pruned "<<p.inside-p.bulk-p.jumps<<" corrections "<<p.corrections<<endl;
            checks+=d;++cells;
        };
        verify({},log);
        if(extra && h>=2) {
            fast::Options cfg{};
            cfg.threshold=n>=65536 && n%65536==0 && extra==1?1:1+rng()%(h-1);
            cfg.scan=0;
            cfg.half_length=64<<int(rng()%5);
            cfg.path=fast::Path::geometry;
            verify(cfg,false);
            if(extra==1) {
                cfg.path=fast::Path::sieve;
                if(n<2000 && n%13==0) cfg.selection=boundary::Selection::ranked;
                if(n==8 || n==27 || n==61) cfg.selection=boundary::Selection::packed;
                if(n==13 || n==122) cfg.selection=boundary::Selection::packet;
                verify(cfg,false);
                cfg.path=fast::Path::folded;
                cfg.scale=n>=65536 && n%65536==0?256:16<<int(rng()%3);
                verify(cfg,false);
            }
        }
        maxn=max(maxn,n);
        ++cases;
    };
    for(int n=1;n<=10000;++n)test(n,0, n%61==0||n==13||n==8||n==27?1:0,false);
    for(int i=0;i<250;i++)test(8+rng()%3000000,i%6,i<12?1:2,false);
    for(int k:{7,11,17,31,64,128,229,521,1024,4096})for(int u:{-1,0,1,k-1,k})
        test(u64(k)*k+u,(k+u+1)%6,2,false);
    for(int i=0;i<20;i++)test(65536ULL*(i+1),i%5,1,false);
    test(100000000,0,0,true);
    if(full){
        for(u64 n:{1000000000ULL,10000000000ULL,99999999989ULL,100000000000ULL,
                   458162758193ULL,594000000000ULL,632814375291ULL,799999999999ULL,
                   881301739369ULL,999999999989ULL,1000000000000ULL})
            test(n,0,0,true);
        for(int t=1;t<=5;++t)test(1000000000000ULL,t,0,false);
    }
    if(!modes[0] || !modes[1] || !modes[2] || !modes[3] || !ranked || !packed || !atlas || !matched)
        throw runtime_error("incomplete branch coverage");
    cout<<"OK data_sets="<<cases<<" calls="<<cells<<" outputs="<<checks<<" max_N="<<maxn
        <<" ordinary="<<modes[0]<<" geometry="<<modes[1]<<" sieve="<<modes[2]
        <<" folded="<<modes[3]<<" ranked_v="<<ranked<<" packed_v="<<packed<<" atlas_v="<<atlas<<" aliases="<<aliases
        <<" skipped="<<skip<<" merged="<<matched<<endl;
}
