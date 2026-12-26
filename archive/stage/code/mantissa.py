"""F8--F12 end-to-end checks. The small DFT matrices are evaluated directly.
Root algebra is R[T]/Phi_p for a small odd p coprime to the modulus; it need
not be a field. The interval correction is an explicit divisor traversal.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt
from random import Random

from folded import endpoints, sieve, diff, exterior, oracle, divisors, factored_interval
from labels import FixedLog
from mixed import RingGrid, ordinary


def inner(n, f, g, mod, order, scale, stats):
    m = isqrt(n)
    H = m.bit_length()
    threshold = 2*H*scale
    log = FixedLog(n)
    A = [0]+[log.upper(i, 1, scale) for i in range(1, m+1)]
    C = [0]+[threshold + log.upper(i, n, scale) for i in range(1, m+1)]
    grid = RingGrid(mod, order, 1)
    e = grid.e
    de, dn = (e+2)//3, (order+2)//3
    r = (32*scale+e*order-1)//(e*order)
    dr = (r+2)//3
    assert de*dn*dr >= scale
    norm = pow(order, -1, mod)

    def digits(a):
        j, w = divmod(a, scale)
        cb, i = divmod(w, de)
        c, b = divmod(cb, dr)
        assert i < de and b < dr and c < dn
        return j, c, b, i

    def encode(v):
        vec = defaultdict(lambda: [grid.zero.copy() for _ in range(order)])
        for i in range(1, m+1):
            j, c, b, a = digits(A[i])
            slot = vec[j, b][c]
            slot[a] = (slot[a]+v[i]) % mod
        return {key:grid.direct(line, 1) for key, line in vec.items()}

    left, right = encode(f), encode(g)
    buf = defaultdict(lambda: [grid.zero.copy() for _ in range(order)])
    for (jl, bl), F in left.items():
        for (jr, br), G in right.items():
            assert bl+br < r
            slots = buf[jl+jr, bl+br]
            for k in range(order):
                w = grid.reduce(ordinary(F[k], G[k], mod))
                for i, x in enumerate(w):
                    slots[k][i] = (slots[k][i]+x) % mod

    # A coefficient of the third array traverses the transpose of its DFT.
    @lru_cache(maxsize=None)
    def pieces(b, j):
        if j < 2*H-2:
            return (order,)*e
        if j > 2*H:
            return (0,)*e
        return tuple(max(0, min(order, 1+(threshold-j*scale-de*b-a)//(de*dr)))
                     for a in range(e))

    @lru_cache(maxsize=None)
    def lam(k, lengths):
        # On the power basis compute the linear form Lambda_{k,b,j} of F10.
        poly = [0]*e
        for a in range(e):
            xi = [0]*a+[1]
            for c in range(max(lengths)):
                u = grid.twist(xi, -k*c)
                poly[a] += sum(ui for ui, lim in zip(u, lengths) if c < lim)
        stats["distinct_weight_rows"] += 1
        return [w*norm % mod for w in poly]

    main = [0]*(m+1)
    for t in range(1, m+1):
        jt, ct, bt, at = digits(C[t])
        for (j, b), slots in buf.items():
            assert b+bt < r
            limits = pieces(b+bt, j+jt)
            if not any(limits):
                continue
            for k, slot in enumerate(slots):
                coeff = grid.twist(slot, at+k*ct)
                main[t] += sum(x*y for x, y in zip(coeff, lam(k, limits)))
        dense = sum(f[x]*g[y] for x in range(1, m+1) for y in range(1, m+1)
                    if A[x]+A[y]+C[t] <= threshold)
        assert (main[t]-dense) % mod == 0, (n, mod, t, main[t], dense)
        stats["main_outputs"] += 1
    # Multiplication by high residues in the extension was used, even though
    # the original three exponent sums fit before any algebra reduction.
    for j in range(2*H-2, 2*H+1):
        states = {pieces(b, j) for b in range(r)}
        assert len(states) <= 18
        stats["max_b_groups"] = max(stats["max_b_groups"], len(states))

    width = min(n, (8*n+scale-1)//scale)
    primes = [i for i, fs in enumerate(sieve(m)) if fs == [(i, 1)]]
    for val, factors in factored_interval(n-width+1, n, primes):
        center = log.upper(val, n, scale)-2
        ds = [x for x in divisors(factors) if x <= m]
        for t in ds:
            for x in ds:
                y, rem = divmod(val//t, x)
                if rem or y > m:
                    continue
                residue = (A[x]+A[y]+C[t]-threshold) % 16
                B = center + (residue-center) % 16
                assert B == A[x]+A[y]+C[t]-threshold
                if B > 0:
                    main[t] += f[x]*g[y]
                    stats["repaired_terms"] += 1
    return [value % mod for value in main]


def solve(n, F, G, mod, order, scale, stats):
    D = endpoints(n)
    if (n < 1 or mod < 2 or order not in (3, 5, 7, 11, 13)
            or gcd(mod, order) != 1 or scale < 1 or set(D) != set(F) or set(D) != set(G)):
        raise ValueError("Check index set, polynomial scale and transform order")
    F, G = {0:0, **F}, {0:0, **G}
    m = isqrt(n)
    f, g = diff(F, m, mod), diff(G, m, mod)
    upper = exterior(n, D, F, G, f, g, sieve(m), mod)
    lower = inner(n, f, g, mod, order, scale, stats)
    return {n//t:(upper[t]+(lower[t] if t <= m else 0)) % mod for t in D}


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(928556)
    stats = Counter()
    for m in (1, 2, 3, 4, 6, 9, 12, 17, 24, 32, 49):
        for j, mod in enumerate((2, 4, 9, 15, 257, 998244353)):
            n = m*m+(0, m, 2*m, 1, m+1, rng.randrange(2*m+1))[j]
            order = (5, 11, 7, 11, 3, 5)[j]
            F, G = ({a:rng.randrange(mod) for a in endpoints(n)} for _ in range(2))
            scale = m if j < 4 else (2*m+3 if j == 4 else m+1)
            got = solve(n, F, G, mod, order, scale, stats)
            assert got == oracle(n, F, G, mod)
            stats["full_tables"] += 1
            stats["outputs"] += len(got)
            stats["largest_n"] = max(stats["largest_n"], n)
    print("PASS three-label packing, spectral threshold, exact repaired table")
    for key in sorted(stats):
        print(key, stats[key])


if __name__ == "__main__":
    run()

