// Full-table comparison with OI Wiki. First run python prepare_wiki.py
// g++ -I deps -O3 -march=native -DNDEBUG -std=gnu++23 compare_wiki.cpp -o compare
#include <bits/stdc++.h>
#include <atcoder/convolution>
#define main old_integer_main
#define ib original_ib
#include "IntegerBlock(2).cpp"
#undef ib
#undef main
#define main old_block_main
#include "BlockConv.cpp"
#undef main
#define IB_NO_MAIN
#include "IntegerBlockFast.cpp"

namespace wiki {
using V = std::vector<int>;
constexpr int M = 998244353;
double nttSeconds;
size_t transformLength;
V get_primes(int n) {
    V p;
    std::vector<bool> mark(n+1);
    for (int i=2;i<=n;i++) if (!mark[i]) {
        p.push_back(i);
        if (i<=n/i) for(int k=i*i;k<=n;k+=i) mark[k]=true;
    }
    return p;
}
V ntt_mul(const V& x, const V& y) {
    auto start=std::chrono::steady_clock::now();
    auto z=atcoder::convolution<M>(x,y);
    nttSeconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    transformLength=1;
    while (transformLength<z.size()) transformLength*=2;
    return z;
}
#include "reference.inc"
}

int main(int argc,char**argv) {
    using namespace std;
    if(argc<3){cerr<<"usage: compare rounds n1 [n2 ...]\n";return 1;}
    int rounds=stoi(argv[1]);
    if(rounds<1)return 1;
    constexpr const char* names[]={"wiki_acl","blockconv","original","fast"};
    cout << "n,round,position,method,seconds,acl_seconds,padded_length,hash64\n" << unitbuf;
    for(int q=2;q<argc;q++) {
        long long n=stoll(argv[q]);
        if (n<=3 || n>=100000000000LL) return 1;
        ib::Table t(n);
        int d=t.d;
        for(int k=0;k<rounds;k++) {
            mt19937 rng(712367+k);
            ib::V f(d+1),g(d+1),ref;
            for(int i=1;i<=d;i++) f[i]=rng()%ib::mod,g[i]=rng()%ib::mod;
            wiki::BlockSieve a(n),b(n);
            for(int i=1;i<=t.m;i++) {
                a.s1[i]=f[i]; b.s1[i]=g[i];
                a.s2[i]=f[d+1-i]; b.s2[i]=g[d+1-i];
            }
            for(int pos=0;pos<4;pos++) {
                int id=(pos+k)%4;
                ib::V h;
                optional<wiki::BlockSieve> c;
                auto start=chrono::steady_clock::now();
                switch(id) {
                    case 0: c.emplace(wiki::block_sieve_convolute(a,b));break;
                    case 1: h=block::solve(n,f,g);break;
                    case 2: h=original_ib::solve(n,f,g);break;
                    case 3: h=ib::solve(n,f,g);break;
                }
                double dt=chrono::duration<double>(chrono::steady_clock::now()-start).count();
                if(!id){
                    h.resize(d+1);
                    for(int i=1;i<=d;i++) h[i]=i<=t.m?c->s1[i]:c->s2[d+1-i];
                }
                if(h.size()!=f.size() || (!ref.empty() && ref!=h)) {
                    cerr<<"Mismatch "<<n<<" "<<k+1<<" "<<names[id]<<"\n";
                    return 2;
                }
                uint64_t hash=0;
                for(int x:h)hash=hash*1000003+x;
                cout<<n<<','<<k+1<<','<<pos+1<<','<<names[id]<<','<<fixed
                    <<setprecision(8)<<dt<<',';
                if(!id)cout<<wiki::nttSeconds<<','<<wiki::transformLength;
                else cout<<',';
                cout<<','<<hash<<'\n';
                if(ref.empty())ref=move(h);
            }
        }
    }
}
