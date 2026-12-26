// Generate formal input and its independent expected answer as LF byte files.
// No candidate code is included here. Negative test values are represented
// by their canonical residues in the actual decimal fields.
#include "oracle.hpp"
#include <array>
#include <charconv>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
using namespace oracle;

struct Counters {
    N cases=0,slots=0,zero=0,minus_one=0,negative_steps=0,terms=0;
};

void row(std::ofstream& f,const Table& values) {
    std::array<char,65536> line;
    auto* at=line.data();
    for(std::size_t i=1;i<values.size();++i) {
        U x=values[i];
        if(x>=P)throw std::logic_error("noncanonical residue");
        at=std::to_chars(at,at+10,x).ptr;
        *at++=i+1==values.size()?'\n':' ';
        if(line.data()+line.size()-at<12 || i+1==values.size()) {
            f.write(line.data(),at-line.data());
            at=line.data();
        }
    }
}
Table sparse(Instance& x) {
    using Point=std::pair<N,U>;
    std::vector<Point> left,right;
    int m=x.m,t=int(std::min<N>(m,x.n/(8400ULL*8400)));
    std::vector<int> id{1,2,3,4,5,7,8,31,32,33,127,128,129,623,624,625,8190,8191,
                        8192,8399,8400,8401,9999,10000,10001,t-1,t,t+1,m-1,m,m+1,m+2,
                        x.d/3,x.d-17,x.d-2,x.d-1,x.d};
    for(int i:id)if(i>=1 && i<=x.d) {
        U a=residue(-std::int64_t(1+i%19));
        U b=residue(i%2?-std::int64_t(1+i%31):std::int64_t(i%29+1));
        left.emplace_back(x.q[i],a);right.emplace_back(x.q[i],b);
        x.f[i]=(x.f[i]+a)%P;
        x.g[i]=(x.g[i]+b)%P;
    }
    Table h(x.d+1);
    for(auto [u,a]:left)for(auto [v,b]:right)if(u<=x.n/v) {
        auto k=std::lower_bound(x.q.begin()+1,x.q.end(),u*v)-x.q.begin();
        h[k]=U((h[k]+N(a)*b)%P);
    }
    for(int i=1;i<=x.d;i++) {
        x.f[i]=(x.f[i]+x.f[i-1])%P;
        x.g[i]=(x.g[i]+x.g[i-1])%P;
        h[i]=(h[i]+h[i-1])%P;
    }
    return h;
}

int main(int argc,char** argv){
    if(argc!=5)throw std::invalid_argument("usage: cases mode n input expected");
    const std::string mode(argv[1]);
    const N end=std::stoull(argv[2]);
    if(end==0 || end>1000000000000ULL || (mode=="many" && end!=10000))
        throw std::invalid_argument("test size");
    std::ofstream in(argv[3],std::ios::binary),ans(argv[4],std::ios::binary);
    in.exceptions(std::ios::badbit|std::ios::failbit);
    ans.exceptions(std::ios::badbit|std::ios::failbit);
    std::mt19937_64 rng(20261226);
    Counters z;
    in<<(mode=="many"?10000:1)<<'\n';
    for(N n=mode=="many"?1:end;n<=end;++n) {
        Instance x(n);
        Table expected(x.d+1);
        if(mode=="sparse")expected=sparse(x);
        else {
            for(int i=1;i<=x.d;++i) {
                const U r=1+rng()%(P-1);
                if(mode=="zero") {x.f[i]=0;x.g[i]=r;}
                else if(mode=="minus") {x.f[i]=P-1;x.g[i]=r;expected[i]=P-r;}
                else if(mode=="both_minus") {x.f[i]=x.g[i]=P-1;expected[i]=1;}
                else if(mode=="descend") {x.f[i]=x.g[i]=residue(-i);}
                else if(mode=="constant") {x.f[i]=U(x.q[i]%P);x.g[i]=residue(-std::int64_t(x.q[i]));}
                else if(mode=="alternating") {
                    x.f[i]=i%2==0?0:P-1;
                    x.g[i]=i%2==0?P-1:0;
                } else if(mode=="digits") {
                    constexpr U special[]{1,9,10,99,100,999,1000,9999,10000,99999,100000,999999,
                                          1000000,9999999,10000000,99999999,100000000,P-1};
                    x.f[i]=P-1;x.g[i]=special[i%18];expected[i]=P-x.g[i];
                } else if(mode=="signed" || mode=="many") {
                    x.f[i]=(i%7==0)?r:residue(i%3==0?-1:-i);
                    x.g[i]=(i%5==0)?P-r:residue(i%2?i:-i);
                } else throw std::invalid_argument("pattern");
            }
            if(mode=="descend" || mode=="constant" || mode=="alternating" || mode=="signed" || mode=="many")
                expected=x.direct(z.terms);
        }
        ++z.cases;
        z.slots+=x.d;
        for(const auto* v:{&x.f,&x.g})for(int i=1;i<=x.d;i++) {
            z.zero+=(*v)[i]==0;
            z.minus_one+=(*v)[i]==P-1;
            z.negative_steps+=(*v)[i]<(*v)[i-1];
        }
        in<<n<<'\n';
        row(in,x.f);
        row(in,x.g);
        row(ans,expected);
    }
    in.close();ans.close();
    std::cout<<z.cases<<' '<<z.slots<<' '<<z.zero<<' '<<z.minus_one<<' '<<z.negative_steps<<' '<<z.terms<<'\n';
}
