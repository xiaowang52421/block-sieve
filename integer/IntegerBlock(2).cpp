// 输入 n 和两行长度 d 的前缀表，输出卷积前缀表。d=m+n/(m+1)，m=floor(sqrt(n))。
// 调用 ib::solve(n,F,G)，向量大小 d+1，按 floor(n/i) 去重后递增排列。
// GNU C++17。1 <= n <= 10^14，输入两张按商值递增排列的前缀表，0 号位为零。
// mod 可换成任意 2 到 10^9+7 的整数。元素需规范化到 [0,mod)。
#include <bits/stdc++.h>
namespace ib {
using namespace std;
using ll = long long;
using V = vector<int>;
constexpr int mod = 998244353;
int root(ll n) {
  int l = 0, r = 10000001;
  while (r - l > 1) {
    int m = (l + r) / 2;
    if (1LL * m * m <= n)
      l = m;
    else
      r = m;
  }
  return l;
}
V solve(ll n, const V& F, const V& G) {
  assert(n >= 1 && n <= 100000000000000LL);
  int m = root(n), r = n / (m + 1), d = m + r;
  assert(F.size() == d + 1u && G.size() == d + 1u && F[0] == 0 && G[0] == 0);
  struct Row {
    int f, g, F, G;
  };
  vector<Row> v(d + 1);
  for (int i = 1; i <= d; i++)
    v[i] = {F[i] - F[i - 1], G[i] - G[i - 1], F[i], G[i]};
  V H(d + 1);
  vector<__int128> delta(d + 2), mid(m + 1);
  // a <= b <= c。c 的范围是商值表中的 [b,j]。
  for (int a = 1; 1LL * a * a * a <= n; a++) {
    ll u = n / a;
    int e = root(u), split = r / a;
    __int128 sum = 1LL * F[a - 1] * G[a - 1] - 1LL * F[e] * G[e];
    for (int b = a; b <= e; b++) {
      int j = b <= split ? d + 1 - a * b : int(u / b);
      auto x = v[a], y = v[b], z = v[j];
      // 输出下标为 a。对角线修正已合并到 sum 初值中。
      sum += 1LL * y.f * z.G + 1LL * y.g * z.F;
      // 输出下标为 b。a=b 时已经算过。
      if (a != b)
        mid[b] +=
            1LL * x.f * (z.G - v[b - 1].G) + 1LL * x.g * (z.F - v[b - 1].F);
      // 输出下标为 c>b。差分累加，避免重复 b=c。
      ll w = 1LL * x.f * y.g + (a == b ? 0 : 1LL * x.g * y.f);
      delta[j + 1] -= w;
    }
    mid[a] += sum;
  }
  // 把所有从 b+1 开始的区间合并。此时 a 的范围为 [1,p]。
  for (int b = 1; b <= m; b++) {
    int p = min<ll>(b, n / (1LL * b * b));
    delta[b + 1] +=
        (1LL * v[b].f * G[p] + 1LL * v[b].g * F[p - (p == b)]) % mod;
  }
  __int128 cur = 0;
  for (int t = 1; t <= d; t++) {
    cur += delta[t];
    H[t] = (cur + (t <= m ? mid[t] : 0)) % mod;
    if (H[t] < 0) H[t] += mod;
  }
  reverse(H.begin() + 1, H.end());
  return H;
}
}  // namespace ib
int main() {
  using namespace std;
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  long long n;
  if (!(cin >> n)) return 0;
  int m = ib::root(n), d = m + n / (m + 1);
  vector<int> F(d + 1), G(d + 1);
  for (auto p : {&F, &G})
    for (int i = 1; i <= d; i++) cin >> (*p)[i];
  auto H = ib::solve(n, F, G);
  for (int i = 1; i <= d; i++) cout << H[i] << (i == d ? '\n' : ' ');
  return 0;
}
