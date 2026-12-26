// Independent finite check of the access-count lemma on [m*m-m+1, m*m].
// Build: g++ -O3 -std=c++17 packet_audit.cpp -o packet_audit
// The packet cap here is a stress-test parameter, not a measurement of word time.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Int = std::uint64_t;
constexpr int max_factors = 16;
constexpr unsigned block_size = 32768;

struct PrimePower {
    Int p;
    unsigned e;
};

struct Factored {
    Int remaining;
    unsigned count;
    std::array<PrimePower, max_factors> factor;
};

struct Data {
    Int tau = 0, triples = 0, roots = 0, full = 0, outside = 0, split = 0, accepted = 0;
};

std::vector<unsigned> make_primes(unsigned limit) {
    std::vector<bool> composite(limit + 1);
    std::vector<unsigned> primes;
    for (unsigned i = 2; i <= limit; ++i) {
        if (composite[i]) continue;
        primes.push_back(i);
        if (i <= limit / i) {
            for (unsigned j = i * i; j <= limit; j += i) composite[j] = true;
        }
    }
    return primes;
}

template<class Callback>
void all_divisors(const Factored& x, unsigned i, Int a, const Callback& visit) {
    if (i == x.count) {
        visit(a);
        return;
    }
    auto [p, e] = x.factor[i];
    for (unsigned j = 0; j <= e; ++j) {
        all_divisors(x, i+1, a, visit);
        if (j < e) a *= p;
    }
}

struct PacketAudit {
    const Factored& v;
    Int m;
    Data& data;
    std::array<Int, max_factors + 1> prefix, size;

    PacketAudit(const Factored& v_, Int m_, Data& data_) : v(v_), m(m_), data(data_) {
        prefix[0] = size[0] = 1;
        for (unsigned i = 0; i < v.count; ++i) {
            auto [p, e] = v.factor[i];
            prefix[i+1] = prefix[i];
            for (unsigned j = 0; j < e; ++j) prefix[i+1] *= p;
            size[i+1] = size[i] * (e+1);
        }
    }

    void process(unsigned i, Int u) {
        if (u > m) {
            ++data.outside;
        } else if (u * prefix[i] <= m) {
            ++data.full;
            data.accepted += size[i];
        } else {
            assert(i > 0);
            ++data.split;
            auto [p, e] = v.factor[i-1];
            for (unsigned j = 0; j <= e; ++j) {
                process(i-1, u);
                if (j < e) u *= p;
            }
        }
    }

    void check(unsigned cap, bool enumerate) {
        unsigned h = 0;
        while (h < v.count && size[h+1] <= cap) ++h;
        auto accepted = data.accepted, before = data.split;
        all_divisors(v, h, 1, [&](Int u) {
            ++data.roots;
            process(h, u);
        });
        const Int n = prefix[v.count];
        const Int d = size[v.count];
        assert(m*m-m < n && n <= m*m);
        // Except for m*m, each complementary divisor pair has exactly one small side.
        assert(2*(data.accepted - accepted) == d + (n == m*m));
        if (enumerate) {
            Int brute = 0;
            for (unsigned i = 1; i <= h; ++i)
                all_divisors(v, i, 1, [&](Int u) {
                    brute += (u <= m && m < u * prefix[i]);
                });
            assert(brute == data.split - before);
        }
        data.tau += d;
        Int count = 1;
        for (unsigned i = 0; i < v.count; ++i) {
            Int e = v.factor[i].e;
            count *= (e+1)*(e+2)/2;
        }
        data.triples += count;
    }
};

void run(unsigned m, const std::vector<unsigned>& primes, unsigned cap) {
    Int n = Int(m)*m;
    std::vector<Factored> items(block_size);
    Data d;
    for (Int lo = n-m+1; lo <= n; lo += block_size) {
        Int hi = std::min(n, lo + block_size-1);
        for (Int i = lo; i <= hi; ++i) {
            items[i-lo].remaining = i;
            items[i-lo].count = 0;
        }
        for (Int p : primes) {
            if (p*p > hi) break;
            for (Int i = (lo+p-1)/p*p; i <= hi; i += p) {
                auto& z = items[i-lo];
                unsigned e = 0;
                while (z.remaining % p == 0) {
                    z.remaining /= p;
                    ++e;
                }
                assert(e && z.count < max_factors);
                z.factor[z.count++] = {p,e};
            }
        }
        for (Int i = lo; i <= hi; ++i) {
            auto& z = items[i-lo];
            if (z.remaining > 1) {
                assert(z.count < max_factors);
                z.factor[z.count++] = {z.remaining,1};
            }
            PacketAudit check(z,m,d);
            assert(check.prefix[z.count] == i);
            check.check(cap, m <= 100000 || i % 113 == 0);
        }
    }
    Int harmonic = 0;
    for (unsigned i = 1; i <= m; ++i) harmonic += m/i;
    assert(d.tau >= harmonic);
    std::cout << n << ',' << m << ',' << cap << ',' << d.tau << ',' << d.triples
        << ',' << d.roots << ',' << d.split << ',' << d.full << ',' << d.outside
        << ',' << d.accepted << ',' << harmonic << std::endl;
}

int main() {
#ifdef NDEBUG
#error Leave asserts enabled for this verifier.
#endif
    auto primes = make_primes(10000000);
    std::cout << "n,H,cap,sum_tau,sum_tau3,packets_initial,packets_split,packets_full,"
                 "packets_skipped,small_divisors,harmonic_lower" << std::endl;
    for (unsigned m : {100u,1000u,10000u,100000u,1000000u,10000000u}) {
        run(m, primes, 16);
        run(m, primes, 64);
    }
}

