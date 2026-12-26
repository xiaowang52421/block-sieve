"""Direct tests for X. Parameters are reduced to small packet sizes.

The approximation test uses Decimal with at least 70 decimal places and
deliberately coarse phases in order to exercise exceptional labels.
"""
from collections import Counter
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from functools import cache
from math import isqrt
from random import Random

from rare_window import divisors, factors, power_part

stats = Counter()


def extract(q0, i, r, k, d, k1, delta):
    # Only row-header quantities are visible to the decoder.
    lo = q0 % (1 << (r+k1))
    hi = q0 >> (r+k)
    gap = min(delta, (1 << (r+k))-(q0 % (1 << (r+k))))
    assert i < delta and delta < 1 << k and d < 1 << k1
    upper = (hi+int(i >= gap))//d
    j = (d & -d).bit_length()-1
    lower = ((lo+i) >> j)*pow(d >> j, -1, 1 << r) % (1 << r)
    stats["high_carry"] += i >= gap
    stats["even_denominator"] += j >= 1
    stats["decoded"] += 1
    return upper, lower


def bit_trials():
    rng = Random(18637)
    for w in range(8, 176):
        for _ in range(700):
            k = rng.randint(3, w-2)
            r = rng.randint(0, w-k)
            k1 = rng.randint(1, k-1)
            delta = (1 << k)-1
            i = rng.randrange(delta)
            d = rng.randint(1, (1 << k1)-1)
            y = rng.randrange(1 << (w-1), 1 << w)
            q0 = y*d-i
            encoded = extract(q0, i, r, k, d, k1, delta)
            assert encoded == (y >> (r+k), y % (1 << r))


def floor(x):
    return int(x.to_integral_value(rounding=ROUND_FLOOR))


def ceil(x):
    return int(x.to_integral_value(rounding=ROUND_CEILING))


def distance(x):
    return min(x-floor(x), ceil(x)-x)


def verify_scale(m, T, Z, R):
    n = m*m+m//2
    W = 2*m
    A = m//2
    S = (8*n+W-1)//W
    lg2 = Decimal(2).ln()

    @cache
    def transform(j):
        return S*Decimal(j).ln()/lg2

    shifts = [Decimal(i)/R for i in range(R//2, 3*R//4+1)]
    scale = Decimal(1)/R
    scores = [sum(distance(transform(y)+s) <= 10*scale for y in range(1, A+1))
              for s in shifts]
    alpha = shifts[scores.index(min(scores))]
    assert min(scores)*len(scores) <= 21*A
    stats["scales"] += 1
    stats["flagged_y"] += min(scores)

    def truncate(x, denominator):
        return Decimal(floor(x*denominator))/denominator

    def get_label(x, y, t):
        z = x//power_part(x, Z)
        Q = (n-W)//z+1
        q = x*y*t//z
        i = q-Q
        delta = n//z-Q+1
        d = q//y
        assert 0 <= i < delta
        a = truncate((transform(Q)+alpha) % 64, 10*R)
        h = truncate(Decimal(S)/Q/lg2, 10*R*delta)
        val = a+i*h-truncate(transform(d) % 64, 10*R)
        error = abs((transform(y)+alpha)-val)
        assert distance(error/64)*64 <= scale
        if distance(val) <= 2*scale:
            return None
        return ceil(val) % 64

    original = Counter()
    computed = Counter()
    for x in range(1, A+1):
        for t in range(1, T+1):
            for y in range((n-W)//(x*t)+1, min(n//(x*t), A)+1):
                v = x*y*t
                expected = ceil(transform(y)+alpha) % 64
                actual = get_label(x, y, t)
                original[x, y, t] += 1
                if actual is None:
                    stats["skips"] += 1
                else:
                    assert actual == expected
                    computed[x, y, t] += 1
                    stats["kept"] += 1

    for y in range(1, A+1):
        if distance(transform(y)+alpha) > 10*scale:
            continue
        for t in range(1, T+1):
            for x in range((n-W)//(y*t)+1, min(n//(y*t), A)+1):
                if get_label(x, y, t) is None:
                    computed[x, y, t] += 1
                    stats["returned"] += 1
    assert computed == original


if __name__ == "__main__":
    bit_trials()
    with localcontext() as ctx:
        ctx.prec = 78
        for params in [(4099, 11, 3, 64), (6182, 13, 5, 96), (12347, 17, 7, 128)]:
            verify_scale(*params)
    assert stats["returned"] == stats["skips"] > 0
    for name, value in sorted(stats.items()):
        print(name, value)

