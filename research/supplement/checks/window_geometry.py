"""Finite tests of K and L. Uses integer counts and disjoint column supports."""
from collections import Counter
from math import isqrt, log, sqrt, prod
from random import Random
from fractions import Fraction

import numpy as np

from rare_window import factors, divisors
from packet_network import least

stats = Counter()


def brute_test(n, W, A, T):
    assert (n-W)/A >= W
    cols = {}
    counts = [0]*A
    for y in range(1, A+1):
        for t in range(1, T+1):
            lo = (n-W)//(y*t)+1
            hi = min(A, n//(y*t))
            if lo <= hi:
                assert lo == hi
                cols[y, t] = hi
                counts[hi-1] += 1
    assert np.array_equal(counts, vectorized(n, W, A, T, 1))
    if len(cols) == 0:
        return
    matrix = np.zeros((A, len(cols)), dtype=np.int64)
    for j, x in enumerate(cols.values()):
        matrix[x-1, j] = 1
    assert np.array_equal(matrix @ matrix.T, np.diag(counts))
    sigma = np.linalg.svd(matrix.astype(float), compute_uv=False)
    assert abs(np.sum(sigma)-sum(map(sqrt, counts))) < 1.e-7
    for r in range(A+1):
        expected = sum(sorted(counts)[:A-r])
        assert abs(float(sigma[r:] @ sigma[r:])-expected) < 1.e-7
        stats["rank_cuts"] += 1
    stats["window_tests"] += 1
    stats["columns"] += len(cols)


def vectorized(n, W, A, T, start):
    x = np.arange(start, A+1, dtype=np.int64)
    high = n//x
    low = (n-W)//x
    qmin = int(low.min())
    qmax = min(int(high.max()), A*T)
    if qmax <= qmin:
        return np.zeros_like(x)
    weights = np.zeros(qmax-qmin+1, dtype=np.int32)
    for t in range(1, T+1):
        begin = (qmin//t+1)*t-qmin
        weights[begin:min(qmax, t*A)-qmin+1:t] += 1 if t*A > qmin else 0
    prefix = weights.cumsum(dtype=np.int64)
    return prefix[np.minimum(high, qmax)-qmin]-prefix[np.minimum(low, qmax)-qmin]


def count_witnesses(m, T, bits):
    n = m*m+m//4
    W = m
    A = m//2
    # Use rescaled bands and make the uniqueness check by enumerating
    # actual full divisor sets rather than just testing the least prime.
    seen = set()
    for i in bits:
        for x in range(m//(1 << (i+1))+1, m//(1 << i)+1):
            for q in range((n-W)//x+1, n//x+1):
                if least(q) <= 2**(i+2):
                    continue
                ps = [p for p, _ in factors(q) if T < p*p and p**4 <= T**3]
                if len(ps) != 1:
                    continue
                t = ps[0]
                y = q//t
                if y > A:
                    continue
                assert x <= A and t <= T and x*y*t == q*x
                candidates = [j for j in divisors(factors(q*x)) if j <= m and j % x == 0]
                assert candidates == [x]
                assert (q*x, x) not in seen
                seen.add((q*x, x))
    stats["forced_pairs"] += len(seen)


def congruence_check():
    # The inequality in L4 holds for fractional lengths as well.
    for g in range(1, 25):
        for k in range(1, 360):
            L = Fraction(k, 7)
            n = int(L//g)
            assert 2*g*(n*L-g*n*(n+1)//2) <= L**2
            stats["shift_sums"] += 1


if __name__ == "__main__":
    rng = Random(20261226)
    for _ in range(90):
        m = rng.randrange(17, 144)
        n = m*m+rng.randrange(2*m+1)
        A = rng.randint(m//3, m-1)
        W = rng.randint(m, n//(A+1))
        T = rng.randint(4, m)
        brute_test(n, W, A, T)
    count_witnesses(6539, 2048, [2, 3, 4])
    congruence_check()
    assert stats["forced_pairs"] > 0
    for key in sorted(stats):
        print(key, stats[key])
    print("m A T rows_observed nonempty total nuclear")
    for b in (10, 13, 16, 18, 20):
        m = 2**b-1
        A = (m+isqrt(b)-1)//isqrt(b)
        T = 1 << int(b**0.8)
        start = (A+1)//2
        data = vectorized(m*m+m, m, A, T, start)
        assert len(data) == A+1-start
        print(m, A, T, len(data), np.count_nonzero(data), data.sum(),
              round(float(np.sqrt(data).sum()), 3))

