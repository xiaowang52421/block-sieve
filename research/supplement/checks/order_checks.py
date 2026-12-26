"""Check the two candidate orders, packed-layout identities and adjoints on small integers.
These tests do not implement or assume a fast packed sorting algorithm.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import isqrt
from random import Random

from block_checks import factors, omega, ordered_divisors
from extension_checks import mu, smooth


@lru_cache(maxsize=None)
def divisors(u):
    return tuple(ordered_divisors(factors(u)))


def candidate_stream(n, width, small, large, row_side, other_side, degree, max_weight, descending):
    low, high, cutoff = row_side
    lo, hi, other = other_side
    order = range(high, low - 1, -1) if descending else range(low, high + 1)
    rows = []
    for z in order:
        if smooth(z, cutoff) != 1:
            continue
        for q in range((n - width) // z + 1, n // z + 1):
            if omega(smooth(z, large)) + omega(smooth(q, large)) > max_weight:
                continue
            r = smooth(q, small)
            base = smooth(r, other)
            first, last = (q + hi - 1) // hi, q // lo
            for s in divisors(r):
                if s % base or omega(s) > degree or not first <= s <= last:
                    continue
                partner = q // s
                assert q % s == 0 and lo <= partner <= hi
                assert smooth(partner, other) == 1
                x, y = (partner, z) if descending else (z, partner)
                assert s * x > width and s * y > width
                rows.append((s, x, y, q))
    return rows


def grouped_sort(items, block):
    # Only the sorting oracle uses comparison sort. Local ordinals travel with the data.
    pieces = defaultdict(list)
    for first in range(0, len(items), block):
        numbered = list(enumerate(items[first:first + block]))
        numbered.sort(key=lambda rec: (rec[1][0], rec[0]))
        start = 0
        while start < len(numbered):
            s = numbered[start][1][0]
            stop = start + 1
            while stop < len(numbered) and numbered[stop][1][0] == s:
                stop += 1
            pieces[s].append((first // block, numbered[start:stop]))
            start = stop
    stream, runs = [], []
    for s in sorted(pieces):
        for owner, values in pieces[s]:
            runs.append((owner, len(stream), len(values)))
            stream.extend(values)
    assert [item for _, item in stream] == sorted(items, key=lambda item: item[0])
    return stream, runs


def restore(stream, runs, values):
    assert len(stream) == len(values)
    blocks = defaultdict(list)
    for owner, start, count in runs:
        blocks[owner].extend((stream[j][0], values[j]) for j in range(start, start + count))
    result = []
    for owner in sorted(blocks):
        entries = sorted(blocks[owner], key=lambda row: row[0])
        assert [rank for rank, _ in entries] == list(range(len(entries)))
        result.extend(value for _, value in entries)
    return result


def test_instance(m, shift, width, T, first_side, second_side, blocksize, rng):
    n = m * m + shift
    A, modulus, B, R, K = m // 3, 676, T + 8, 6, 9
    assert isqrt(n) == m and n - width > A * width
    active = [[False] + [rng.randrange(7) != 0 for _ in range(size)] for size in (A, A, T)]
    data = [[rng.randrange(modulus) if flag else 0 for flag in row] for row in active]
    xs, ys, ts = data
    left = candidate_stream(n, width, T, B, first_side, second_side, R, K, False)
    right = candidate_stream(n, width, T, B, second_side, first_side, R, K, True)
    left_pairs, left_runs = grouped_sort(left, blocksize)
    right_pairs, right_runs = grouped_sort(right, blocksize + 1)
    keys = [item[1][:3] for item in left_pairs]
    assert keys == [item[1][:3] for item in right_pairs]
    assert len(keys) == len(set(keys))
    for a, b in zip(keys, keys[1:]):
        if a[0] == b[0]:
            assert a[1] < b[1] and a[2] > b[2]
    Xmin, Xmax, Zx = first_side
    Ymin, Ymax, Zy = second_side

    # A third construction checks the whole set, including candidates with zero payloads.
    oracle = set()
    for z in range(Xmin, Xmax + 1):
        if smooth(z, Zx) != 1:
            continue
        for e in range(Ymin, Ymax + 1):
            if smooth(e, Zy) != 1:
                continue
            for s in range((n - width) // (z * e) + 1, n // (z * e) + 1):
                if smooth(s, T) == s and omega(s) <= R and omega(smooth(z * e * s, B)) <= K:
                    oracle.add((s, z, e))
    assert oracle == set(keys)
    stats = Counter(candidates=len(keys))
    stats["tied"] = sum(v > 1 for v in Counter(s for s, _, _ in keys).values())

    @lru_cache(maxsize=None)
    def basic(side, z, smooth_part):
        out = tuple(data[side][z * d] if z * d <= A else 0 for d in divisors(smooth_part))
        # Recompute via a vector-valued Mobius transform. Indices use each function's
        # own divisor ordering and zero-padding before matrix superposition.
        if len(out) <= 5:
            total = [0] * 5
            for d in divisors(smooth_part):
                for c in divisors(d):
                    mult = mu(d // c)
                    for j, k in enumerate(divisors(c)):
                        if z * k <= A:
                            total[j] += mult * data[side][z * k]
            assert total[:len(out)] == list(out) and not any(total[len(out):])
        else:
            stats["long"] += 1
        return dict(zip(divisors(smooth_part), out))

    def payload(side, z, q, s, cut):
        u = smooth(q, cut)
        original = basic(side, z, u)
        return {a: original[a] for a in divisors(s) if a == smooth(a, cut)}

    direct, actual = [[0] * (length + 1) for length in (A, A, T)], [[0] * (length + 1)
                                                                   for length in (A, A, T)]
    out_left, out_right = [], []
    seen = set()
    for (_, (s, z, e, q)), (_, (_, _, _, q2)) in zip(left_pairs, right_pairs):
        lx, ly = payload(0, z, q, s, Zx), payload(1, e, q2, s, Zy)
        dx, dy = Counter(), Counter()
        for a, b in product(lx, ly):
            if s % (a * b):
                continue
            x, y, t = z * a, e * b, s // (a * b)
            if x > A or y > A or t > T:
                continue
            assert x * y * t == z * e * s and (x, y, t) not in seen
            seen.add((x, y, t))
            dx[a] += ly[b] * ts[t]
            dy[b] += lx[a] * ts[t]
            actual[2][t] += lx[a] * ly[b]
        out_left.append(dx)
        out_right.append(dy)
    for side, prev, hits, runs, out in ((0, left, left_pairs, left_runs, out_left),
                                        (1, right, right_pairs, right_runs, out_right)):
        for item, cotangent in zip(prev, restore(hits, runs, out)):
            natural = item[side + 1]
            for a, val in cotangent.items():
                actual[side][natural * a] += val
    direct_triples = set()
    for x, y in product(range(1, A + 1), repeat=2):
        z, e = x // smooth(x, Zx), y // smooth(y, Zy)
        if not (Xmin <= z <= Xmax and Ymin <= e <= Ymax):
            continue
        for t in range((n - width) // (x * y) + 1, min(T, n // (x * y)) + 1):
            v = x * y * t
            s = v // (z * e)
            if omega(s) > R or omega(smooth(v, B)) > K:
                continue
            direct_triples.add((x, y, t))
            direct[0][x] += ys[y] * ts[t]
            direct[1][y] += xs[x] * ts[t]
            direct[2][t] += xs[x] * ys[y]
    assert direct_triples == seen
    for mask, orig, result in zip(active, direct, actual):
        assert all(not ok or (v - w) % modulus == 0 for ok, v, w in zip(mask, orig, result))
    stats["triples"] = len(seen)
    stats["instances"] = 1
    stats["directions"] = 3
    return stats


def main():
    if not __debug__:
        raise RuntimeError("Python assertions are required")
    rng = Random(20261227)
    totals = Counter()
    for m in (33, 57, 88):
        A = m // 3
        for xside, yside in (((1, A, 1), (1, A, 2)), ((2, A - 1, 3), (1, A, 5)),
                             ((1, A, 7), (2, A - 1, 2)), ((1, A, 2), (1, A, 2))):
            for shift in (0, m, 2 * m):
                for swap in (False, True):
                    first, second = (yside, xside) if swap else (xside, yside)
                    totals.update(test_instance(m, shift, 2 * m, 31, first, second,
                                                rng.choice([3, 5, 8, 17]), rng))
    print(dict(totals))
    assert all(totals[key] > 0 for key in ("long", "triples", "tied"))
    print("PASS")


if __name__ == "__main__":
    main()
