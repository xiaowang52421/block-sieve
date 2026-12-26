// g++ -O3 -march=native -DNDEBUG -std=gnu++23 bench.cpp -o bench
// Optional: put the original IntegerBlock(2).cpp beside this file and add -DIB_COMPARE.
#include <bits/stdc++.h>
#ifdef IB_COMPARE
#define ib original_ib
#define main original_main
#include "IntegerBlock(2).cpp"
#undef main
#undef ib
#endif
#define IB_NO_MAIN
#include "IntegerBlockFast.cpp"

int main(int argc, char** argv) {
    using namespace std;
    if (argc < 3) {
        cerr << "usage: bench repetitions n1 [n2 ...]\n";
        return 1;
    }
    int reps = stoi(argv[1]);
    if (reps < 1) return 1;
    cout << "n,round,method,seconds,hash64\n" << unitbuf;
    for (int a = 2; a < argc; ++a) {
        long long n = stoll(argv[a]);
        if (n < 1 || n > ib::max_n) return 1;
        int d = ib::Table(n).d;
        ib::V F(d+1), G(d+1);
        mt19937 gen(712367);
        for (int j = 1; j <= d; ++j) {
            F[j] = gen() % ib::mod;
            G[j] = gen() % ib::mod;
        }
        for (int k = 1; k <= reps; ++k) {
            ib::V first;
            auto run = [&](const char* name, auto solver) {
                auto start = chrono::steady_clock::now();
                ib::V result = solver(n, F, G);
                double sec = chrono::duration<double>(chrono::steady_clock::now()-start).count();
                if (result.size() != F.size() || (!first.empty() && first != result)) {
                    cerr << "mismatch, n = " << n << '\n';
                    exit(2);
                }
                uint64_t hash = 0;
                for (int x : result) hash = hash * 1000003 + x;
                cout << n << ',' << k << ',' << name << ',' << fixed << setprecision(8)
                     << sec << ',' << hash << '\n';
                if (first.empty()) first = move(result);
            };
#ifdef IB_COMPARE
            if (k % 2) run("original", original_ib::solve);
#endif
            run("fast", ib::solve<>);
#ifdef IB_COMPARE
            if (k % 2 == 0) run("original", original_ib::solve);
#endif
        }
    }
}
