// Fixed-modulus word algorithm, specialized to b = 2 and 64-bit lanes.
// Computes Dirichlet convolution and BOTH adjoint products in one traversal.
// Build without -DNDEBUG. Example: g++ -O3 -std=c++17 packed_dirichlet.cpp -o packed_dirichlet
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using Word = std::uint64_t;
using Bit = std::uint8_t;
using Bits = std::vector<Bit>;
constexpr unsigned W = 64;

struct Row {
    unsigned lo, hi;
    std::size_t offset;
};

struct Layout {
    unsigned m;
    std::vector<unsigned> prime, spf, pll, pi, first;
    std::vector<std::vector<unsigned>> powers;
    std::vector<Row> rows;
    std::size_t word_count = 0;

    explicit Layout(unsigned size) : m(size), spf(m+1), pll(m+1), pi(m+1), first(m+2) {
        assert(m >= 1 && m <= (1u << 30));
        // Euler sieve. pll[d] is the largest prime factor, pll[1] = 0.
        for (unsigned i = 2; i <= m; ++i) {
            if (!spf[i]) {
                spf[i] = i;
                prime.push_back(i);
            }
            pll[i] = std::max(spf[i], pll[i/spf[i]]);
            pi[i] = unsigned(prime.size());
            for (unsigned p : prime) {
                if (p > spf[i] || p > m/i) break;
                spf[i*p] = p;
            }
        }
        powers.resize(2);
        for (unsigned p : prime) {
            for (unsigned a = 1, v = p; ; ++a) {
                if (powers.size() == a) powers.emplace_back();
                powers[a].push_back(v);
                if (v > m/p) break;
                v *= p;
            }
        }
        for (unsigned d = 1; d <= m; ++d) {
            first[d] = unsigned(rows.size());
            unsigned lo = pi[pll[d]], hi = pi[m/d];
            for (unsigned a = 1; lo < hi; ++a) {
                rows.push_back({lo, hi, word_count});
                word_count += (hi-lo+W-1)/W;
                if (a+1 == powers.size()) break;
                const auto &p = powers[a+1];
                hi = unsigned(std::upper_bound(p.begin(), p.end(), m/d)-p.begin());
            }
        }
        first[m+1] = unsigned(rows.size());
    }

    const Row& row(unsigned d, unsigned a) const {
        assert(a && first[d]+a <= first[d+1]);
        return rows[first[d]+a-1];
    }

    std::vector<unsigned> divisors(unsigned u) const {
        std::vector<unsigned> out = {1};
        while (u > 1) {
            unsigned p = spf[u], amount = unsigned(out.size()), power = 1;
            do {
                power *= p;
                u /= p;
                for (unsigned j = 0; j < amount; ++j) out.push_back(out[j]*power);
            } while (u > 1 && spf[u] == p);
        }
        return out;
    }

    template<class Fn>
    void entries(Fn fn) const {
        for (unsigned d = 1; d <= m; ++d) {
            for (unsigned j = first[d]; j < first[d+1]; ++j) {
                const Row& r = rows[j];
                unsigned a = j-first[d]+1;
                for (unsigned i = r.lo; i < r.hi; ++i) {
                    fn(d*powers[a][i], r.offset+(i-r.lo)/W, (i-r.lo)%W);
                }
            }
        }
    }
};

struct Packed {
    const Layout& l;
    Bits scalar;
    std::vector<Word> data;

    explicit Packed(const Layout& layout)
        : l(layout), scalar(l.m+1), data(l.word_count+1) {}
    Packed(const Layout& layout, const Bits& x) : Packed(layout) {
        assert(x.size() == scalar.size());
        scalar = x;
        l.entries([&](unsigned k, std::size_t w, unsigned shift) {
            data[w] |= Word(x[k]) << shift;
        });
    }

    Word read(unsigned d, unsigned j, unsigned i) const {
        if (!j) return Word(0)-scalar[d];
        const Row& r = l.row(d,j);
        assert(r.lo <= i && i < r.hi);
        std::size_t w = r.offset+(i-r.lo)/W;
        unsigned shift = (i-r.lo)%W;
        Word x = data[w] >> shift;
        if (shift) x |= data[w+1] << (W-shift);
        return x;
    }

    // Unused high bits of x are zero. Two aligned words cover any slice.
    void add(unsigned d, unsigned j, unsigned i, Word x) {
        if (!j) {
            scalar[d] ^= Bit(__builtin_parityll(x));
            return;
        }
        const Row& r = l.row(d,j);
        assert(r.lo <= i && i < r.hi);
        std::size_t w = r.offset+(i-r.lo)/W;
        unsigned shift = (i-r.lo)%W;
        data[w] ^= x << shift;
        if (shift) data[w+1] ^= x >> (W-shift);
    }

    Bits unpack() const {
        Bits out = scalar;
        l.entries([&](unsigned k, std::size_t w, unsigned shift) {
            out[k] ^= Bit((data[w] >> shift)&1);
        });
        return out;
    }
};

struct Result {
    Bits h, adj_f, adj_g;
    Word terms, batches;
};

Result multiply(const Layout& l, const Bits& f, const Bits& g, const Bits& r) {
    Packed F(l,f), G(l,g), R(l,r), H(l), A(l), B(l);
    H.scalar[1] = f[1]&g[1];
    A.scalar[1] = g[1]&r[1];
    B.scalar[1] = f[1]&r[1];
    Word terms = 1, batches = 0;
    for (unsigned u = 1; u <= l.m; ++u) {
        if (l.first[u] == l.first[u+1]) continue;
        auto divisors = l.divisors(u);
        for (unsigned a = 1; a <= l.first[u+1]-l.first[u]; ++a) {
            const auto& dest = l.row(u,a);
            for (unsigned i = dest.lo; i < dest.hi; i += W) {
                unsigned len = std::min(W,dest.hi-i);
                Word mask = ~Word(0) >> (W-len);
                Word w = R.read(u,a,i) & mask, val = 0;
                for (unsigned d : divisors) {
                    for (unsigned j = 0; j <= a; ++j) {
                        Word v = F.read(d,j,i), z = G.read(u/d,a-j,i);
                        val ^= v & z;
                        A.add(d,j,i,w & z);
                        B.add(u/d,a-j,i,w & v);
                        ++batches;
                        terms += len;
                    }
                }
                H.add(u,a,i,val & mask);
            }
        }
    }
    return {H.unpack(), A.unpack(), B.unpack(), terms, batches};
}

int main() {
#ifdef NDEBUG
#error Compile this verifier with assertions enabled.
#endif
    std::mt19937 rng(430451);
    std::vector<unsigned> sizes;
    for (unsigned i = 1; i <= 200; ++i) sizes.push_back(i);
    for (unsigned i = 0; i < 50; ++i) sizes.push_back(201+rng()%30000);
    for (unsigned i : {65536,100000,360360,1000000,2000000}) sizes.push_back(i);
    std::cout << "length,terms,batches,rows,words_per_table,checked_outputs\n";
    for (unsigned m : sizes) {
        Bits f(m+1), g(m+1), r(m+1);
        for (unsigned i = 1; i <= m; ++i) {
            f[i] = Bit(rng()&1);
            g[i] = Bit(rng()&1);
            r[i] = Bit(rng()&1);
        }
        Layout layout(m);
        auto actual = multiply(layout,f,g,r);
        Bits h(m+1), a(m+1), b(m+1);
        Word terms = 0;
        for (unsigned x = 1; x <= m; ++x) {
            for (unsigned y = 1; y <= m/x; ++y) {
                h[x*y] ^= f[x]&g[y];
                a[x] ^= g[y]&r[x*y];
                b[y] ^= f[x]&r[x*y];
                ++terms;
            }
        }
        assert(h == actual.h && a == actual.adj_f && b == actual.adj_g);
        assert(terms == actual.terms);
        std::cout << m << ',' << terms << ',' << actual.batches << ','
                  << layout.rows.size() << ',' << layout.word_count << ',' << 3*m << '\n';
    }
}
