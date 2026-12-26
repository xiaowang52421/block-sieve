"""Exact reference for the fixed-modulus block convolution construction.

Input tables are dictionaries of prefix values at ALL distinct n//i.
Output uses exactly those keys. No floating point arithmetic is used.
This checks the mathematical construction; it deliberately evaluates the
small lookup functions and logarithm bounds directly in Python. It does
not simulate the fast Turing multiplier or claim its asymptotic run time.
Python 3.10+, no third-party packages.
"""
from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt, prod
from random import Random

from labels import FixedLog


def endpoints(n):
    m = isqrt(n)
    return sorted(set(range(1, m+1)) | {n//i for i in range(1, m+1)})


def sieve(m):
    f = [[] for _ in range(m+1)]
    for p in range(2, m+1):
        if f[p]:
            continue
        for u in range(p, m+1, p):
            v, a = u, 0
            while v % p == 0:
                v //= p
                a += 1
            f[u].append((p, a))
    return f


def factored_interval(lo, hi, primes):
    if hi < lo:
        return
    rem = list(range(lo, hi+1))
    fac = [[] for _ in rem]
    for p in primes:
        if p*p > hi:
            break
        for j in range((-lo) % p, len(rem), p):
            a = 0
            while rem[j] % p == 0:
                rem[j] //= p
                a += 1
            fac[j].append((p, a))
    for i, r in enumerate(rem):
        if r > 1:
            fac[i].append((r, 1))
        yield lo+i, fac[i]


def divisors(fac):
    # Low primes are the low digits of this ordered list.
    out = [1]
    for p, a in fac:
        out = [d*p**j for j in range(a+1) for d in out]
    return out


def diff(table, m, mod):
    return [0] + [(table[i]-table[i-1]) % mod for i in range(1, m+1)]


def sum_into(a, b, sign, mod):
    for j in range(min(len(a), len(b))):
        a[j] = (a[j]+sign*b[j]) % mod


def zeta(values, edges, mod, inverse=False, transpose=False):
    for u, v in (reversed(edges) if inverse != transpose else edges):
        a, b = (u, v) if transpose else (v, u)
        sum_into(values[a], values[b], -1 if inverse else 1, mod)


def exterior(n, D, F, G, f, g, fac, mod):
    """All terms having at least one large index, by ranked subset products."""
    m = isqrt(n)
    cutoff = n//(m+1)
    large_f = [0]+[(F[n//i]-F[m]) % mod if i <= cutoff else 0 for i in range(1, m+1)]
    large_g = [0]+[(G[n//i]-G[m]) % mod if i <= cutoff else 0 for i in range(1, m+1)]
    H = dict.fromkeys(D, 0)
    small = [0]*(m+1)
    for s in range(1, m+1):
        if any(e == 1 for _, e in fac[s]):
            continue
        limit = m//s
        U = [a for a in range(1, limit+1)
             if all(e == 1 for _, e in fac[a]) and gcd(a, s) == 1]
        low = set(U)
        deg = {i: len(fac[i]) for i in U}
        edges = [(i//p, i) for p in range(2, limit+1) if len(fac[p]) == 1 and fac[p][0][1] == 1
                 for i in range(p, limit+1, p) if i in low]
        # Reverse the inverse zeta step for the two transposed maps.
        wa = {i: [0]*(2*deg[i]+1) for i in U}
        wb = {i: [0]*(2*deg[i]+1) for i in U}
        for i in U:
            wa[i][deg[i]], wb[i][deg[i]] = large_f[s*i], large_g[s*i]
        for w in (wa, wb):
            zeta(w, edges, mod, inverse=True, transpose=True)
        for a in divisors(fac[s]):
            b = s//a
            A = {i: [0]*deg[i]+[f[a*i]] for i in U}
            B = {i: [0]*deg[i]+[g[b*i]] for i in U}
            for w in (A, B):
                zeta(w, edges, mod)
            C = {i: [0]*(2*deg[i]+1) for i in U}
            ubar = {i: [0]*(deg[i]+1) for i in U}
            vbar = {i: [0]*(deg[i]+1) for i in U}
            for i in U:
                for j, x in enumerate(A[i]):
                    for k, y in enumerate(B[i]):
                        C[i][j+k] += x*y
                        ubar[i][j] += wa[i][j+k]*y
                        vbar[i][k] += wb[i][j+k]*x
            zeta(C, edges, mod, inverse=True)
            for w in (ubar, vbar):
                zeta(w, edges, mod, transpose=True)
            for i in U:
                small[s*i] += C[i][deg[i]]
                H[a*i] += ubar[i][deg[i]]
                H[b*i] += vbar[i][deg[i]]
    for i in range(1, m+1):
        small[i] = (small[i]+small[i-1]) % mod
    for t in D:
        H[t] = (H[t] if t <= m else small[n//t]) % mod
    return H


def pack(xs, width):
    return sum(a << (width*j) for j, a in enumerate(xs))


def unpack(x, width, count):
    mask = (1 << width) - 1
    return [(x >> (width*i)) & mask for i in range(count)]


def packed_add(a, b, width, count, mod):
    return pack(((x+y) % mod for x, y in zip(unpack(a, width, count),
                                            unpack(b, width, count))), width)


class DivisorPackets:
    """Pack a full prefix of the prime-power axes. Return along the same edges."""

    def __init__(self, fac, cap, f, g, A, C, mod, stats):
        self.m, self.cap, self.mod = len(f)-1, cap, mod
        self.stats = stats
        self.width = max(4, mod.bit_length())
        self.data = {}
        self.parents = {}
        self.acc = defaultdict(int)
        for d in range(1, self.m+1):
            self.data[d, 0] = (f[d], g[d], A[d] % 16, C[d] % 16)
            count = 1
            for i, (prime, e) in enumerate(fac[d], 1):
                if count*(e+1) > cap:
                    break
                children = [(d//(prime**j), i-1) for j in range(e, -1, -1)]
                self.data[d, i] = self.join([self.data[key] for key in children], count)
                self.parents[d, i] = (children, count)
                count *= e+1

    def join(self, words, count):
        return tuple(pack(fields, self.width*count) for fields in zip(*words))

    def fetch(self, factors, values, sizes, i, u):
        if u > self.m:
            self.stats["zero packets"] += 1
            return (0, 0, 0, 0)
        d = u*values[i]
        if d <= self.m:
            self.stats["full packets"] += 1
            return self.data[d, i]
        self.stats["split packets"] += 1
        p, e = factors[i-1]
        return self.join([self.fetch(factors, values, sizes, i-1, u*p**j)
                          for j in range(e+1)], sizes[i-1])

    def save(self, key, count, word):
        self.acc[key] = packed_add(self.acc[key], word, self.width, count, self.mod)

    def scatter(self, factors, values, sizes, i, u, word):
        if u > self.m:
            return
        d = u*values[i]
        if d <= self.m:
            self.save((d, i), sizes[i], word)
            return
        p, e = factors[i-1]
        for j, block in enumerate(unpack(word, self.width*sizes[i-1], e+1)):
            self.scatter(factors, values, sizes, i-1, u*p**j, block)

    def collect(self):
        for key, (children, count) in reversed(self.parents.items()):
            for child, word in zip(children, unpack(self.acc[key], self.width*count,
                                                   len(children))):
                self.save(child, count, word)
        return [0]+[self.acc[d, 0] for d in range(1, self.m+1)]


def ceil_log_q(a, b, S):
    """ceil(S log2(a/b)) by exact powers for the finite verifier."""
    A, B = a**S, b**S
    if A >= B:
        return ((A-1)//B).bit_length()
    return 1-(B//A).bit_length()


def one_fiber(n, v, factors, s, period, k, packets, last, logs):
    """Apply one [x*y*t=v] correction. Low axes form an entire packet."""
    size = [1]
    values = [1]
    h = 0
    for p, e in factors:
        values.append(values[-1]*p**e)
        size.append(size[-1]*(e+1))
        if size[-1] <= packets.cap:
            h += 1
    a, count, r = size[h], size[-1], len(factors)+1
    high = divisors(factors[h:])
    packets.stats["outer slots"] += len(high)
    packets.stats["all divisors"] += count
    packets.stats["longest packet"] = max(packets.stats["longest packet"], a)
    fields = [packets.fetch(factors, values, size, h, u) for u in high]
    # The theory uses one precomputed conversion table per small shape.
    # Here each table entry is evaluated directly to test the masks.
    width = packets.width
    coeffwidth = (count*packets.mod**2).bit_length()
    mask = (1 << coeffwidth)-1
    shifts = [coeffwidth*(2*r*i + sum(i//b for b in size[1:]) % r)
              for i in range(count)]
    A, B = defaultdict(int), defaultdict(int)
    ts = []
    for j, (wf, wg, wa, wc) in enumerate(fields):
        tags = unpack(wa, width, a)
        ts.extend(unpack(wc, width, a))
        for i, (x, y) in enumerate(zip(unpack(wf, width, a), unpack(wg, width, a))):
            A[tags[i]] += x << shifts[j*a+i]
            B[tags[i]] += y << shifts[j*a+i]
    result = [0]*count
    center = logs.upper(v, n, s) - 2
    for u, left in A.items():
        for w, right in B.items():
            if not left or not right:
                continue
            encoded = left*right
            for i, shift in enumerate(shifts):
                ti = count-1-i
                tag = ts[ti]
                total = center + ((u+w+tag-center) % 16)
                q = total + k*period
                if last:
                    keep = total > 0
                else:
                    keep = q <= 0 < q + (u % 2) + (w % 2) + (tag % 2)
                if keep:
                    z = ((encoded >> shift) & mask) + ((encoded >> (shift + coeffwidth*r)) & mask)
                    result[ti] = (result[ti]+z) % packets.mod
    for j, d in enumerate(high):
        word = pack(result[j*a:(j+1)*a], width)
        packets.scatter(factors, values, size, h, d, word)


def plain_fiber(v, factors, m, f, g, A, C, period, k, last, mod, out):
    divs = divisors(factors)
    for x in divs:
        if x > m:
            continue
        for y in divs:
            if y > m or v % (x*y):
                continue
            t = v//(x*y)
            if t > m:
                continue
            q = A[x]+A[y]+C[t]+k*period
            hit = q > 0 if last else q <= 0 < q + A[x] % 2 + A[y] % 2 + C[t] % 2
            if hit:
                out[t] = (out[t]+f[x]*g[y]) % mod


def ordinary_product(A, B):
    """Unsigned Kronecker substitution with provably disjoint coefficient slots."""
    w = max(1, (min(len(A), len(B))*max(A)*max(B)).bit_length())
    return unpack(pack(A, w)*pack(B, w), w, len(A)+len(B)-1)


def core(n, f, g, fac, mod, fine, levels, cap, extra, near, stats):
    m = len(f)-1
    primes = [p for p in range(2, m+1) if fac[p] == [(p, 1)]]
    logs = FixedLog(n)
    if extra:
        # Deliberately perturb some exact ceilings to stress the error interval.
        X = [0]+[ceil_log_q(i, 1, fine)+(i % 3 == 0) for i in range(1, m+1)]
        Z = [0]+[ceil_log_q(i, n, fine)+(i % 5 == 0) for i in range(1, m+1)]
    else:
        X = [0]+[logs.upper(i, 1, fine) for i in range(1, m+1)]
        Z = [0]+[logs.upper(i, n, fine) for i in range(1, m+1)]

    def bounds(j):
        return ([-((-x) >> j) for x in X], [-((-z) >> j) for z in Z])

    A, C = bounds(levels)
    U, V = [0]*(max(A)+1), [0]*(max(A)+1)
    for i in range(1, m+1):
        U[A[i]] += f[i]
        V[A[i]] += g[i]
    base = ordinary_product(U, V)
    sums = [0]
    for value in base:
        sums.append(sums[-1]+value)
    H = [0]+[sums[max(0, min(len(base), 1-C[t]))] % mod for t in range(1, m+1)]

    def correct(s, j, k, last=False):
        divisor = 1 << (4*k*(j+1))
        hi = n//divisor
        lo = max(1, -(-(n*(s-8))//(divisor*s)))
        period = 4*s*(j+1)
        modulus = mod**(k+1)
        out = [0]*(m+1)
        packets = DivisorPackets(fac, cap, f, g, A, C, modulus, stats) if k <= near else None
        for v, factors in factored_interval(lo, hi, primes):
            if packets is not None:
                one_fiber(n, v, factors, s, period, k, packets, last, logs)
            else:
                stats["plain far fibers"] += 1
                plain_fiber(v, factors, m, f, g, A, C, period, k, last, modulus, out)
        if packets is not None:
            out = packets.collect()
        return out

    for j in reversed(range(levels)):
        A, C = bounds(j)
        s = fine >> j
        P = 4*s*(j+1)
        w = [max(0, (-v)//P) for v in C]
        powers = [mod**q for q in range(max(max(w), max(A)//P)+2)]
        accum = [0]*(m+1)
        for ax, ay in product(range(2), repeat=2):
            U, V = [0]*P, [0]*P
            for i in range(1, m+1):
                u, r = divmod(A[i], P)
                if A[i] % 2 == ax:
                    U[r] += f[i]*powers[u]
                if A[i] % 2 == ay:
                    V[r] += g[i]*powers[u]
            prod0 = ordinary_product(U, V)
            for i in range(P, len(prod0)):
                prod0[i-P] += mod*prod0[i]
            for t in range(1, m+1):
                for q in range(1-(ax+ay+C[t] % 2), 1):
                    u, r = divmod(q-C[t], P)
                    if u >= 0:
                        accum[t] += prod0[r]*powers[w[t]-u]
        for k in range(1, max(w)+1):
            lower = correct(s, j, k)
            for t in range(1, m+1):
                if w[t] < k:
                    assert lower[t] == 0
                else:
                    accum[t] -= lower[t]*powers[w[t]-k]
                    stats["nonzero lower digits"] += int(lower[t] != 0)
        for t in range(1, m+1):
            assert accum[t] >= 0 and accum[t] % powers[w[t]] == 0
            stats["higher digits"] += int(accum[t] >= mod*powers[w[t]])
            H[t] = (H[t]+accum[t]//powers[w[t]]) % mod
    A, C = X, Z
    missing = correct(fine, 0, 0, last=True)
    return [(a+b) % mod for a, b in zip(H, missing)]


def solve(n, F, G, modulus, *, fine, levels, cap, extra=False, near=8):
    """Compute the full table. fine is a power of two. cap limits divisors per packet."""
    if n < 1 or modulus < 2 or cap < 1 or fine < 1 or fine & (fine-1):
        raise ValueError("Require n,cap >= 1; modulus >= 2; fine a positive power of 2.")
    if levels < 0 or fine >> levels == 0 or near < 0:
        raise ValueError("The coarsest scale must be positive and near nonnegative.")
    D = endpoints(n)
    if set(F) != set(D) or set(G) != set(D):
        raise ValueError("The inputs must each have exactly the floor quotients as keys.")
    F = {0: 0, **F}
    G = {0: 0, **G}
    m = isqrt(n)
    f, g = diff(F, m, modulus), diff(G, m, modulus)
    fac = sieve(m)
    H = exterior(n, D, F, G, f, g, fac, modulus)
    stats = Counter()
    inner = core(n, f, g, fac, modulus, fine, levels, cap, extra, near, stats)
    result = {n//t: (H[t]+(inner[t] if t <= m else 0)) % modulus for t in D}
    return result, stats


def oracle(n, F, G, p):
    D = endpoints(n)
    mass = {d: F[d]-(F[D[j-1]] if j else 0) for j, d in enumerate(D)}
    return {q: sum(mass[i]*G[q//i] for i in D if i <= q) % p for q in D}


def run_tests():
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are active.")
    rng = Random(20261224)
    count = max_packet = 0
    totals = Counter()
    examples = [*range(1, 130), 192, 210, 255, 256, 257, 400, 511, 512, 513,
                720, 900, 1024, 1729, 3024, 4095, 4096, 4097, 7560, 10000,
                16384, 27720, 65536]
    for n in examples:
        m = isqrt(n)
        D = endpoints(n)
        for j, p in enumerate((2, 3, 6, 17, 998244353)):
            F, G = ({d: rng.randrange(p) for d in D} for _ in range(2))
            scale = max(8, 1 << (max(1, m//2).bit_length()))
            caps = (1, 3, 5, 8, 16)
            result, stats = solve(n, F, G, p, fine=scale, levels=1+j%3, cap=caps[j],
                                  extra=bool((n+j) % 2), near=j%3)
            want = oracle(n, F, G, p)
            assert result == want, (n, p, [(t, result[t], want[t]) for t in D if result[t] != want[t]])
            max_packet = max(max_packet, stats.pop("longest packet"))
            totals.update(stats)
            count += 1
    assert min(totals[k] for k in ("nonzero lower digits", "higher digits", "full packets",
                                   "split packets", "zero packets", "plain far fibers")) > 0
    print(f"PASS: {count} full table comparisons, n up to {max(examples)}, max packet = {max_packet}")
    for key in sorted(totals):
        print(f"{key}: {totals[key]}")


def run_large_tests():
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are active.")
    examples = [(83160, 998244353), (262143, 2), (262144, 6), (262145, 3),
                (360360, 17), (720720, 998244353), (1000000, 4), (1048576, 2),
                (1048577, 998244353), (1441440, 7)]
    for i, (n, b) in enumerate(examples):
        rng = Random(n)
        D = endpoints(n)
        F, G = ({d: rng.randrange(b) for d in D} for _ in range(2))
        scale = 1 << max(4, isqrt(n).bit_length()-1)
        result, stats = solve(n, F, G, b, fine=scale, levels=4, cap=8+3*i,
                              extra=bool(i % 2), near=i % 4)
        assert result == oracle(n, F, G, b), (n, b)
        print(f"PASS: n={n}, b={b}, d={len(D)}, splits={stats['split packets']}")


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true", help="Also run the ten larger examples")
    args = parser.parse_args()
    run_tests()
    if args.large:
        run_large_tests()



