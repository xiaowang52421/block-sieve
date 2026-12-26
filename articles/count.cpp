#include <bits/stdc++.h>
using namespace std;
using i64 = long long;

int root(i64 n) {
    i64 x = sqrt((double)n);
    return int(x + ((x + 1) * (x + 1) <= n) - (x * x > n));
}

void count_pairs(i64 n) {
    int m = root(n), d = m + n / (m + 1), H = 0;
    while (1LL * (H + 1) * (H + 1) * (H + 1) <= n) ++H;
    int L = bit_width((unsigned long long)n);
    int e = bit_width(unsigned(L - 1)), A = 35 * L * e;
    int h = A < H ? A - 1 : H;
    int B = max(1024, 1280 * root(L) * e / 3);
    vector<int> next(h + 1), last(h + 1);
    i64 all = 0, outer = 0, two = 0, three = 0;
    for (int a = 1; a <= H; ++a) {
        int r = root(n / a);
        all += r - a + 1;
        if (a <= h) next[a] = a, last[a] = r;
    }

    for (int R = d, l; R > 0; R = l - 1) {
        bool big = R > m;
        l = max(big ? m + 1 : 1, R - B + 1);
        i64 hi = big ? d + 1 - l : n / l;
        int top = min({h, R, root(hi)});
        auto take = [&](int a, int r) {
            assert(r >= next[a] && r <= last[a] && 1LL * a * r <= hi);
            outer += r - next[a] + 1;
            next[a] = r + 1;
        };
        for (int a = 1; a <= top; ++a) {
            int b = next[a], r = min<i64>(last[a], hi / a);
            if (b > r) continue;
            take(a, r);
            if (b == a) ++b;
            int x = max({4, 2 * a + 1, (b + 1) / 2});
            int y = (r - 1) / 2;
            int u = max(4 * a + 1, (b + 3) / 4);
            int v = (r - 3) / 4;
            if (4 * a <= top && v - u + 1 >= 8) {
                v -= (v - u + 1) % 4;
                assert(next[2 * a] <= x && next[4 * a] <= u);
                take(2 * a, 2 * v + 1);
                take(4 * a, v);
                three += v - u + 1;
                if (2 * u - x >= 8) two += (2 * u - x) / 4 * 4;
            } else if (2 * a <= top && y - x + 1 >= 8) {
                assert(next[2 * a] <= x);
                take(2 * a, y);
                two += (y - x + 1) / 4 * 4;
            }
        }
    }
    for (int a = 1; a <= h; ++a) assert(next[a] == last[a] + 1);
    cout << n << ' ' << all << ' ' << outer << ' ' << two << ' '
         << three << ' ' << outer - two - 3 * three << '\n';
}

int main() {
    for (i64 n : {1000000000LL, 10000000000LL, 100000000000LL,
                  8191LL * 8191 * 8191, 1LL << 39,
                  8401LL * 8401 * 8401, 1000000000000LL})
        count_pairs(n);
}
