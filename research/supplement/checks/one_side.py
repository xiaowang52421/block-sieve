"""Finite checks for the one-sided transform and the order still needed by W7.

All tags and prime bounds are intentionally small. Numpy integer products
replace the external asymptotic circuit. Partner entries are read individually.
"""
from collections import Counter
from functools import cache
from math import isqrt, prod
from random import Random

import numpy as np

from packet_network import divisors, factors, least, mobius, omega, power_part

stats = Counter()


@cache
def divs(n):
    return tuple(divisors(factors(n)))


def test_w(n, W, Z, T, cut, rng):
    m = isqrt(n)
    A = m*4//5
    p = 169
    x = [0]+[rng.randrange(p) for _ in range(A)]
    y = [0]+[rng.randrange(p) for _ in range(A)]
    h = [0]+[rng.randrange(p) for _ in range(T)]
    key = [0]*(A+1)
    for norm in range(1, A+1):
        key[norm] = rng.randrange(4)

    def tag(a, b, t):
        return (key[a]+key[b]-t) % 4 != 2

    ref = [np.zeros(k+1, dtype=np.int64) for k in (A, A, T)]
    out = [np.zeros_like(a) for a in ref]
    for a in range(1, A+1):
        for t in range(1, T+1):
            for b in range((n-W)//(a*t)+1, min(A, n//(a*t))+1):
                if not tag(a, b, t):
                    continue
                ref[0][a] += h[t]*y[b]
                ref[1][b] += h[t]*x[a]
                ref[2][t] += x[a]*y[b]
                stats["nonzero_terms"] += 1

    rows = [z for z in range(1, A+1) if least(z) > Z and n//z > (n-W)//z]
    lo = [(n-W)//z+1 for z in rows]
    widths = [n//z-u+1 for z, u in zip(rows, lo)]
    delta = max(widths)
    small = {power_part(q, Z) for u, l in zip(lo, widths) for q in range(u, u+l)}
    # Include all divisors of every encountered small part.
    periods = sorted({a for s in small for a in divs(s)})
    offset = {(d, r): k for k, (d, r) in enumerate(
        (d, r) for d in periods for r in sorted({u % d for u in lo}))}
    # Keep only the inner columns with at least one left-hand incidence.
    M = np.zeros((len(rows), len(offset), cut), dtype=np.int64)
    N = np.zeros((len(offset), delta), dtype=np.int64)
    for (d, r), k in offset.items():
        N[k, (-r) % d::d] = 1

    def vec(z, s):
        D = divs(s)
        return [x[z*a] if z*a <= A else 0 for a in D]

    for j, z in enumerate(rows):
        for d in periods:
            for s in divs(d):
                if len(divs(s)) <= cut:
                    vals = vec(z, s)
                    M[j, offset[d, lo[j] % d], :len(vals)] += mobius(d//s)*np.array(vals, dtype=np.int64)
    # Sum over middle coordinates for each vector lane.
    packed = np.einsum('jkh,ki->jih', M, N) % p
    dual = np.zeros_like(packed)
    for j, z in enumerate(rows):
        for i in range(widths[j]):
            q = lo[j]+i
            v = z*q
            s = power_part(q, T)
            e = q//s
            d = power_part(q, Z)
            actual = vec(z, d)
            if len(actual) > cut:
                assert not packed[j, i].any()
                stats["long_position"] += 1
            else:
                assert list(packed[j, i, :len(actual)]) == actual
                assert not packed[j, i, len(actual):].any()
                actual = list(packed[j, i, :len(actual)])
                stats["short_position"] += 1
            for k, (a, fx) in enumerate(zip(divs(d), actual, strict=True)):
                X = z*a
                if X > A:
                    continue
                for b in divs(s//a):
                    Y, t = e*b, s//a//b
                    if Y > A or t > T or not tag(X, Y, t):
                        continue
                    assert X*Y*t == v
                    # This is the unbatched access still required in W7.
                    if len(actual) <= cut:
                        dual[j, i, k] += y[Y]*h[t]
                    else:
                        out[0][X] += y[Y]*h[t]
                    out[1][Y] += fx*h[t]
                    out[2][t] += fx*y[Y]
                    stats["partner_access"] += 1
    dual_left = np.einsum('jih,ki->jkh', dual, N)
    for j, z in enumerate(rows):
        for d in periods:
            column = dual_left[j, offset[d, lo[j] % d]]
            for s in divs(d):
                if len(divs(s)) > cut:
                    continue
                for k, a in enumerate(divs(s)):
                    if z*a <= A:
                        out[0][z*a] += mobius(d//s)*column[k]
    for calculated, reference in zip(out, ref, strict=True):
        assert np.array_equal(calculated % p, reference % p)
        stats["outputs"] += len(calculated)-1
    stats["tests"] += 1


def tails():
    for axes in ((1, 1, 1, 1, 1, 1, 1), (2, 3, 2, 1, 1), (5, 3, 1, 2)):
        primes = (2, 3, 5, 7, 11, 13, 17)
        P = prod(p**a for p, a in zip(primes, axes))
        for c in range(4):
            for d in divs(P):
                if min(omega(d), omega(P//d)) > c:
                    continue
                for h in range(1, len(axes)+1):
                    part = prod(primes[j]**axes[j] for j in range(h))
                    local = power_part(d, primes[h-1])
                    assert min(omega(local), omega(part//local)) <= c
                    stats["tails"] += 1


if __name__ == "__main__":
    rng = Random(924)
    for i in range(40):
        m = rng.randint(73, 164)
        test_w(m*m+rng.randint(0, 2*m), rng.randint(m//3, 2*m),
               (2, 3, 5)[i % 3], (7, 11, 19)[i//3 % 3], i % 11+1, rng)
    tails()
    assert stats["short_position"] and stats["long_position"]
    assert stats["nonzero_terms"] == stats["partner_access"]
    for k, v in stats.items():
        print(k, v)

