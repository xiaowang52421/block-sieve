// Independent exact oracle. It deliberately avoids sorting triples,
// polynomial products, reciprocal division and the candidate's block code.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <vector>

namespace oracle {
using U=std::uint32_t;
using N=std::uint64_t;
using R=__uint128_t;
constexpr U P=998244353;
using Table=std::vector<U>;
inline int root(N x) {
    N r=N(std::sqrt(static_cast<long double>(x)));
    while((r+1)*(r+1)<=x)++r;
    while(r*r>x)--r;
    return int(r);
}
inline U residue(std::int64_t x) {
    x%=P;
    return U(x<0?x+P:x);
}
struct Instance {
    N n;
    int m,d;
    std::vector<N> q;
    Table f,g;
    explicit Instance(N n_):n(n_),m(root(n)),q(1,0) {
        for(N j=1;j<=n;) {
            N v=n/j;
            q.push_back(v);
            j=n/v+1;
        }
        std::reverse(q.begin()+1,q.end());
        d=int(q.size())-1;
        if(N(d)!=m+n/(m+1))throw std::logic_error("quotient count");
        f.resize(d+1);
        g.resize(d+1);
    }
    Table direct(N& terms) const {
        Table dx(m+1),dy(m+1),result(d+1);
        for(int i=1;i<=m;i++) {
            dx[i]=residue(std::int64_t(f[i])-f[i-1]);
            dy[i]=residue(std::int64_t(g[i])-g[i-1]);
        }
        for(int i=1;i<=d;i++) {
            const N v=q[i];
            int r=root(v);
            R total=0;
            for(int j=1;j<=r;j++) {
                const N index=v/j;
                int k=index<=N(m)?int(index):d+1-int(n/index);
                total+=N(dx[j])*g[k]+N(dy[j])*f[k];
            }
            result[i]=U((total%P+P-N(f[r])*g[r]%P)%P);
            terms+=r;
        }
        return result;
    }
};
}
