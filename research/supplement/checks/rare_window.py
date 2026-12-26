"""Finite cross-checks of I and J. All cutoffs are scaled down deliberately.

The program uses ordinary dictionaries and exhaustive small windows, not the
asymptotically fast word operations. Run in this directory without -O.
"""
from collections import Counter
from functools import cache
from math import isqrt, prod
from random import Random

from window_sieve import reference

stats = Counter()


@cache
def factors(x):
    return tuple(reference(x).items())


def power_part(v, bound):
    return prod(p**j for p, j in factors(v) if p <= bound)


def count(v, lo, hi, repeated):
    return sum((j if repeated else 1) for p, j in factors(v) if lo < p <= hi)


def divisors(axes):
    seq = [1]
    for p, j in axes:
        seq = [a*p**h for h in range(j+1) for a in seq]
    return seq


def mixed(left, right, ds, modulus):
    """Compute all products by the integer lifting in I9."""
    grade = [sum(j for _, j in factors(a)) for a in ds]
    X = [a*modulus**h for a, h in zip(left, grade, strict=True)]
    Y = [a*modulus**h for a, h in zip(right, grade, strict=True)]
    width = (len(ds)*max(X)*max(Y)).bit_length()+1
    value = prod(sum(a << (width*h) for h, a in enumerate(row)) for row in (X, Y))
    old = (1 << width)-1
    result = []
    for j, w in enumerate(grade):
        block = (value >> (width*j)) & old
        quot, rem = divmod(block, modulus**w)
        assert rem == 0
        result.append(quot % modulus)
    return result[::-1]


def check(n, W, T, bound, modulus, min_count, packet_size, cutoff):
    m = isqrt(n)
    A = m*3//4
    Z, J = (19, 23) if T < 11 else (37, 41)
    rng = Random(n+min_count)
    limits = (A, A, T)
    values = [[0]+[rng.randrange(modulus) for _ in range(k)] for k in limits]
    expected = [[0]*(k+1) for k in limits]
    received = [[0]*(k+1) for k in limits]
    # A second array gives independent tagged projections of all three legs.
    for k, V in enumerate(values):
        for j in range(k+4, len(V), 17):
            V[j] = 0

    def nu(a):
        return count(a, 1, T, True)

    def heavy(a):
        return count(a, 1, bound, True) >= cutoff

    def typical(a):
        return bool(count(a, T, Z, False) and count(a, J, bound, False))

    def accumulate(dest, x, y, t):
        d = (x, y, t)
        for k in range(3):
            h, j = (k+1) % 3, (k+2) % 3
            dest[k][d[k]] = (dest[k][d[k]]+values[h][d[h]]*values[j][d[j]]) % modulus

    def keep(x, y, t):
        return min(nu(x*t), nu(y*t)) >= min_count

    raw = set()
    for x in range(1, A+1):
        for t in range(1, T+1):
            for y in range((n-W)//(x*t)+1, min(n//(x*t), A)+1):
                stats["unfiltered"] += 1
                if keep(x, y, t):
                    raw.add((x, y, t))
                    accumulate(expected, x, y, t)

    produced = set()

    def mark(x, y, t, leg):
        key = (x, y, t)
        assert key in raw and key not in produced, (n, key, leg)
        produced.add(key)
        stats["triples_"+leg] += 1

    for rev in (0, 1):
        for x in range(1, A+1):
            if not heavy(x):
                continue
            for q in range((n-W)//x+1, n//x+1):
                for t in divisors(factors(power_part(q, T))):
                    y = q//t
                    if t > T or y > A or rev and heavy(y) or not keep(x, y, t):
                        continue
                    X, Y = (y, x) if rev else (x, y)
                    mark(X, Y, t, "exception")
                    accumulate(received, X, Y, t)

    def group(v, d, e, s, species):
        axes = factors(s)
        ds = divisors(axes)
        assert d*e*s == v and all(a*b == s for a, b in zip(ds, reversed(ds)))
        h, size = 0, 1
        while h < len(axes) and size*(axes[h][1]+1) <= packet_size:
            size *= axes[h][1]+1
            h += 1

        def long_column(k):
            initial = d if k == 0 else e
            def visit(z, i):
                P = prod(p**a for p, a in axes[:i])
                if z > A:
                    return [0]*prod(a+1 for _, a in axes[:i])
                if z*P <= A:
                    stats["full_packets"] += 1
                    return [z*a for a in divisors(axes[:i])]
                stats["crossings"] += 1
                if nu(v//z) < min_count:
                    stats["pruned"] += 1
                    return [0]*prod(a+1 for _, a in axes[:i])
                p, exponent = axes[i-1]
                assert all(r > p for r, _ in factors(z))
                return [a for j in range(exponent+1) for a in visit(z*p**j, i-1)]

            lifted = [x for c in divisors(axes[h:]) for x in visit(initial*c, h)]
            def allowed(x, a):
                if x == 0 or x > A or heavy(x) or nu(s//a) < min_count:
                    return 0
                if species == 0:
                    return x if k == 1 or not typical(x) else 0
                if species == 1:
                    return x if typical(x) == (k == 0) else 0
                return x if typical(x) else 0

            result = [allowed(x, a) for x, a in zip(lifted, ds, strict=True)]
            assert result == [allowed(initial*a, a) for a in ds]
            return result

        indices = [long_column(0), long_column(1), [t if t <= T else 0 for t in ds]]
        for i, x in enumerate(indices[0]):
            if not x:
                continue
            for j, y in enumerate(indices[1]):
                if y and s % (ds[i]*ds[j]) == 0 and s//(ds[i]*ds[j]) <= T:
                    mark(x, y, s//(ds[i]*ds[j]), str(species))
        data = [[values[k][x] for x in indices[k]] for k in range(3)]
        for k in range(3):
            out = mixed(data[(k+1) % 3], data[(k+2) % 3], ds, modulus)
            for i, x in enumerate(indices[k]):
                if x:
                    received[k][x] = (received[k][x]+out[i]) % modulus
        stats["groups_"+str(species)] += 1

    for species in range(3):
        P = bound if species == 2 else T
        for d in range(1, A+1):
            if power_part(d, P) != 1 or species < 2 and typical(d) or species == 2 and d*J > A:
                continue
            for q in range((n-W)//d+1, n//d+1):
                if species == 2 and count(q, T, Z, False) < 2:
                    if not any(T < p <= Z and a >= 2 for p, a in factors(q)):
                        stats["discarded_q"] += 1
                        continue
                    stats["square_saved"] += 1
                s = power_part(q, P)
                e = q//s
                if e > A:
                    continue
                L, R = (e, d) if species == 1 else (d, e)
                group(d*q, L, R, s, species)
    assert produced == raw and expected == received, (n, raw-produced)
    stats["windows"] += 1
    stats["entries"] += sum(limits)
    factors.cache_clear()


if __name__ == "__main__":
    # q has just one designated prime, with multiplicity two.
    for r in (0, 1):
        check(11*31*11*37*5, 125, 7, 73, 16, r, 16, 30)
    rng = Random(20846)
    for i in range(36):
        m = rng.randrange(90, 690)
        n = m*m+rng.randrange(2*m+1)
        check(n, rng.randrange(m//4, 2*m), (7, 13)[i % 2], 73,
              (4, 9, 17, 676, 998244353)[i % 5], i % 4, (2, 5, 12, 20)[i//2 % 4],
              (3, 5, 40)[i % 3])
    for key in ("square_saved", "crossings", "pruned", "triples_0", "triples_1",
                "triples_2", "triples_exception", "discarded_q"):
        assert stats[key] > 0, key
    for key in sorted(stats):
        print(key, stats[key])

