// GNU C++17，模 998244353。输入 n，随后两行各 d 个递增商值对应的前缀和。
// D = sorted(unique(floor(n/i))), d = |D|。函数参数 F、G 下标从 1 开始，第 0
// 项为零。 调用 auto H = block::solve(n, F, G)。删除 main 即可放进模板库。
#include <bits/stdc++.h>
namespace block {
using namespace std;
using I = long long;
using V = vector<int>;
constexpr int M = 998244353;
int add(int a, int b) { return a + b >= M ? a + b - M : a + b; }
int sub(int a, int b) { return a < b ? a - b + M : a - b; }
int mul(int a, int b) { return (I)a * b % M; }
int power(int a, int n) {
  int s = 1;
  for (; n; n /= 2, a = mul(a, a))
    if (n & 1) s = mul(s, a);
  return s;
}
int root(I n) {
  int m = sqrt(n);
  while ((I)m * m > n) --m;
  while ((I)(m + 1) * (m + 1) <= n) ++m;
  return m;
}
// Paired DIF / DIT transforms, no bit reversal.
void conv(V& a, V& b) {
  int N = a.size();
  V w(N / 2);
  auto step = [&](int h, bool inv) {
    w[0] = 1;
    int z = power(3, (M - 1) / (2 * h));
    if (inv) z = power(z, M - 2);
    for (int i = 1; i < h; i++) w[i] = mul(w[i - 1], z);
    for (int i = 0; i < N; i += 2 * h)
      for (int j = 0; j < h; j++) {
        int k = i + j, l = k + h;
        if (inv) {
          int u = a[k], v = mul(a[l], w[j]);
          a[k] = add(u, v);
          a[l] = sub(u, v);
        } else {
          int u = a[k], v = a[l];
          a[k] = add(u, v);
          a[l] = mul(sub(u, v), w[j]);
          u = b[k];
          v = b[l];
          b[k] = add(u, v);
          b[l] = mul(sub(u, v), w[j]);
        }
      }
  };
  for (int h = N / 2; h; h /= 2) step(h, false);
  int r = power(N, M - 2);
  for (int i = 0; i < N; i++) a[i] = mul(mul(a[i], b[i]), r);
  for (int h = 1; h < N; h *= 2) step(h, true);
}
// P 可手动指定为 2 的幂。默认值是经验选取，影响速度和空间。
V solve(I n, const V& F, const V& G, int P = 0) {
  assert(1 <= n && n <= 100000000000000LL);
  int m = root(n), r = n / (m + 1), d = m + r;
  assert(F.size() == d + 1u && G.size() == d + 1u && F[0] == 0 && G[0] == 0);
  if (!P) {
    P = 16;
    while (P < (m < 100000 ? 3 : 6) * m && P < (1 << 23)) P *= 2;
  }
  assert(P >= 4 && P <= (1 << 23) && !(P & (P - 1)));
  V H(d + 1), A(P), B(P);
  struct Cell {
    int f, g, id;
  };
  vector<Cell> v(m + 1);
  int K = 2 * P - 3;
  double S = (K + 2) / log(double(max(2LL, n)));
  for (int i = 1; i <= m; i++) {
    auto& x = v[i];
    x = {sub(F[i], F[i - 1]), sub(G[i], G[i - 1]), int(S * log(double(i)))};
    A[x.id] = add(A[x.id], x.f);
    B[x.id] = add(B[x.id], x.g);
  }
  // x 或 y 超过 m。商 n/t 在表中的位置为 d+1-t。
  for (int t = 1; t <= r; t++) {
    int& z = H[d + 1 - t];
    for (int i = 1, k = d + 1 - t; k > m; i++, k -= t)
      z = add(z,
              add(mul(sub(F[k], F[m]), v[i].g), mul(sub(G[k], G[m]), v[i].f)));
  }
  conv(A, B);
  auto weight = [&](int x, int y) {
    int w = mul(v[x].f, v[y].g);
    return x == y ? w : add(w, mul(v[y].f, v[x].g));
  };
  // 小输出精确计算，同时扣掉循环卷积中的低半段。
  int last = 0;
  for (int i = 1; i <= m; i++) {
    int end = m / i;
    for (int j = i; j <= m; j++) {
      int k = v[i].id + v[j].id;
      if (j > end && k >= P) break;
      int w = weight(i, j);
      if (j <= end) H[i * j] = add(H[i * j], w);
      if (k < P) A[k] = sub(A[k], w);
      if (k == P - 1) last = add(last, w);
    }
  }
  for (int i = 1; i <= m; i++) H[i] = add(H[i], H[i - 1]);
  for (int i = 1; i < P; i++) A[i] = add(A[i], A[i - 1]);
  int low = sub(mul(F[m], G[m]), A.back());
  for (int t = 1; t <= r; t++) {
    int k = K - v[t].id - P;
    int z = k >= 0 ? add(low, A[k]) : k == -2 ? sub(low, last) : low;
    H[d + 1 - t] = add(H[d + 1 - t], z);
  }
  // B[k] 为标签不超过 k 的最大下标。
  for (int k = 0, j = 0; k < P; k++) {
    while (j < m && v[j + 1].id <= k) ++j;
    B[k] = j;
  }
  auto inv = [&](int k) { return k < 0 ? 0 : k >= P ? m : B[k]; };
  // 枚举 a<=b<=c，修正精确上界和近似上界之间的差集。
  for (int a = 1; a <= m; a++) {
    I u = n / a;
    int R = K - v[a].id;
    if ((I)a * a > u && 2 * v[a].id > R) break;
    int start = 1 + min<I>(u / m, inv(R - v[m].id));
    for (int b = max(a, start); b <= m; b++) {
      int x = min<I>(m, u / b), y = inv(R - v[b].id);
      if (max(x, y) < b) break;
      if (x == y) continue;
      auto fix = [&](int t, int i, int j) {
        if (t > r) return;
        int &z = H[d + 1 - t], w = weight(i, j);
        z = x > y ? add(z, w) : sub(z, w);
      };
      for (int c = max(b, min(x, y) + 1); c <= max(x, y); c++) {
        fix(a, b, c);
        if (a != b) fix(b, a, c);
        if (b != c) fix(c, a, b);
      }
    }
  }
  return H;
}
}  // namespace block
int main() {
  using namespace std;
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  long long n;
  if (!(cin >> n)) return 0;
  int m = block::root(n), d = m + n / (m + 1);
  vector<int> F(d + 1), G(d + 1);
  for (auto p : {&F, &G})
    for (int i = 1; i <= d; i++) cin >> (*p)[i];
  auto H = block::solve(n, F, G);
  for (int i = 1; i <= d; i++) cout << H[i] << (i == d ? '\n' : ' ');
}
