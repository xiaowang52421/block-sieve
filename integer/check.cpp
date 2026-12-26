// g++ -O2 -std=gnu++17 -D_GLIBCXX_ASSERTIONS check.cpp -o check
#define IB_NO_MAIN
#include "IntegerBlockFast.cpp"
using namespace std;
using ib::V;
using ll = long long;
mt19937_64 rng(20261225);
long long cases = 0;

void require(bool ok, ll n, int mod, int i) {
    if (!ok) {
        cerr << "Mismatch n=" << n << " mod=" << mod << " index=" << i << '\n';
        exit(2);
    }
}

// Construct D by actual quotient runs, independent of ib::Table.
vector<ll> quotients(ll n) {
    vector<ll> d{0};
    for (ll i=1; i<=n; i=n/(n/i)+1) d.push_back(n/i);
    reverse(d.begin()+1,d.end());
    ib::Table t(n);
    require(t.d+1==int(d.size()),n,0,0);
    for (int i=1;i<=t.d;++i)
        require(t.value(i)==d[i] && t.index(d[i])==i,n,0,i);
    return d;
}

template<int P>
void test(int n, int mode) {
    auto d=quotients(n);
    int len=int(d.size());
    V f(n+1),g(n+1),h(n+1),F(len),G(len);
    for(int i=1;i<=n;i++) {
        if(mode==0) f[i]=rng()%P, g[i]=rng()%P;
        if(mode==1) f[i]=P-1, g[i]=(i%2 ? P-1:1);
        if(mode==2) f[i]=1, g[i]=1;
        if(mode==3) f[i]=(i==1), g[i]=rng()%P;
        if(mode==4) f[i]=0, g[i]=P-1;
        if(mode==5) f[i]=(i%2 ? P-1:1), g[i]=(i%3 ? 0:P-1);
    }
    for(int i=1;i<=n;i++)
        for(int j=1;i*j<=n;j++) h[i*j]=(h[i*j]+1LL*f[i]*g[j])%P;
    for(int i=1;i<=n;i++) {
        f[i]=(f[i]+f[i-1])%P;
        g[i]=(g[i]+g[i-1])%P;
        h[i]=(h[i]+h[i-1])%P;
    }
    for(int k=1;k<len;k++) F[k]=f[d[k]],G[k]=g[d[k]];
    auto H=ib::solve<P>(n,F,G);
    require(H.size()==d.size() && H[0]==0,n,P,0);
    for(int k=1;k<len;k++) require(H[k]==h[d[k]],n,P,k);
    ++cases;
}

// An independent O(sum sqrt(D[i])) check on arbitrary tables.
// Does not use the sorted-triple decomposition or fast index map.
template<int P>
void tableTest(ll n,int type) {
    auto d=quotients(n);
    int len=int(d.size());
    V F(len),G(len);
    for(int i=1;i<len;i++) {
        F[i]=type ? (i&1 ? P-1:0) : int(rng()%P);
        G[i]=type ? (i%3==1 ? 1:P-1) : int(rng()%P);
    }
    auto H=ib::solve<P>(n,F,G);
    for(int k=1;k<len;k++) {
        ll v=d[k],acc=0;
        int j=1;
        for(;1LL*j*j<=v;++j) {
            int p=int(lower_bound(d.begin()+1,d.end(),v/j)-d.begin());
            require(p<len && d[p]==v/j,n,P,k);
            acc=(acc+1LL*(F[j]-F[j-1])*G[p]+1LL*(G[j]-G[j-1])*F[p])%P;
        }
        acc=(acc-1LL*F[j-1]*G[j-1])%P;
        require(H[k]==(acc+P)%P,n,P,k);
    }
    ++cases;
}

int main() {
    for(int n=1;n<=3000;n++) test<998244353>(n,0);
    for(int n=1;n<=600;n++) {
        test<2>(n,n%6);
        test<12>(n,n%6);
        test<1000000000>(n,n%6);
        test<1000000007>(n,n%6);
    }
    for(int k=1;k<=32;k++) for(int j=-1;j<=1;j++) {
        test<998244353>(max(1,k*k*k+j),0);
        test<12>(max(1,k*k+j),0);
        test<1000000007>(k*(k+1)+j,0);
    }
    for(int i=0;i<312;i++) test<998244353>(1+rng()%20000,i%6);
    for(int k: {4096, 16384, 20480, 32768}) {
        tableTest<998244353>(1LL*k*k-1,0);
        tableTest<1000000007>(1LL*k*k,1);
        tableTest<12>(1LL*k*(k+1)+1,0);
    }
    for(int i=0;i<1000000;i++) {
        ll n=1+rng()%ib::max_n;
        ll s=ib::root(n);
        require(s*s<=n && (s+1)*(s+1)>n,n,0,0);
        ll b=2+rng()%((1<<19)-1);
        ll u=(rng()%10000001)*b+(i%2?b-1:0);
        auto rec=UINT64_MAX/b+1;
        require(ll((__uint128_t(u)*rec)>>64)==u/b,u,0,int(b));
    }
    cout<<cases<<" full-table checks and 1000000 root/reciprocal checks passed\n";
}
