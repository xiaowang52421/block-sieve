"""Dense oracles for the sparse tensor transform and the coded adjoint."""
from collections import defaultdict
from itertools import combinations, product
from math import isqrt

from algebra import LocalRing


def check_normal_paths(rng):
    addresses = list(product(range(3), repeat=5))
    layers = []
    for shear in (True, False, True, True, False, True):
        pairs = [tuple(rng.sample(range(3), 3)) for _ in range(5)]
        factors = [rng.choice([1, 3, 5, 7]) for _ in range(5)]
        layers.append((shear, pairs, factors))
    counters = [0, 0, 0]

    def score(pair, digit):
        lo, hi, _ = pair
        return (digit == hi) - (digit == lo)

    def normal(pairs, x):
        return abs(sum(score(p, digit) for p, digit in zip(pairs, x))) <= 1

    def direct(a, layer):
        shear, pairs, factors = layer
        for axis, triple in enumerate(pairs):
            b = defaultdict(int)
            for x, value in a.items():
                pos = x[axis]
                if shear:
                    b[x] += value
                    if pos == triple[1]:
                        z = x[:axis] + (triple[0],) + x[axis + 1:]
                        b[z] += value
                else:
                    z = x[:axis] + (triple[pos],) + x[axis + 1:]
                    b[z] += value * pow(factors[axis], pos, 8)
            a = {z: v % 8 for z, v in b.items() if v % 8}
        return a

    def suffix(a, start):
        for layer in layers[start:]:
            a = direct(a, layer)
        return a

    for _ in range(20):
        original = {x: rng.randint(1, 7) for x in rng.sample(addresses, 12)}
        oracle = suffix(original, 0)
        result = defaultdict(int)
        active = original
        for index, layer in enumerate(layers):
            shear, pairs, _ = layer
            if not shear:
                active = direct(active, layer)
                continue
            pre = {x: v for x, v in active.items() if not normal(pairs, x)}
            sources = {x: v for x, v in active.items() if normal(pairs, x)}
            counters[0] += len(pre)
            for x, v in suffix(pre, index).items():
                result[x] += v
            full = direct(sources, layer)
            post = {x: v for x, v in full.items() if not normal(pairs, x)}
            counters[1] += len(post)
            for x, v in suffix(post, index + 1).items():
                result[x] += v
            candidates = defaultdict(int)
            for x, v in sources.items():
                choices = [i for i, digit in enumerate(x) if digit == pairs[i][1]]
                for j in (0, 1):
                    for axes in combinations(choices, j):
                        z = list(x)
                        for i in axes:
                            z[i] = pairs[i][0]
                        z = tuple(z)
                        if normal(pairs, z):
                            candidates[z] += v
            active = {x: v % 8 for x, v in candidates.items() if v % 8}
            assert active == {x: v for x, v in full.items() if normal(pairs, x)}
        counters[2] += len(active)
        for x, v in active.items():
            result[x] += v
        assert oracle == {x: v % 8 for x, v in result.items() if v % 8}
    assert min(counters) > 0
    return counters


def count_hits(runs, d, ell, sign):
    """Count exact dyadic hits in a run-length encoded score string."""
    threshold = 64 ** 2 * d * ell

    def hit(value):
        return value > 0 and value ** 2 > threshold

    partial = defaultdict(int)
    full = 0
    lo = 0
    for length, score in runs:
        score *= sign
        hi = lo + length
        first, last = lo // d, (hi - 1) // d
        if first == last:
            partial[first] += score * length
        else:
            partial[first] += score * ((first + 1) * d - lo)
            partial[last] += score * (hi - last * d)
            full += (last - first - 1) * hit(score * d)
        lo = hi
    return full + sum(hit(x) for x in partial.values())


def check_true_thresholds(rng):
    """Use the actual K0=64 and b0, without materializing 2^H addresses."""
    checked, truncations = 0, 0
    for exponent in (24, 54, 67, 96):
        g = h_total = 1 << exponent
        h, ell, depth = h_total - 1, exponent + 1, 4
        b = h // (64 * (depth + 1) * ell)
        dmax = 1
        while dmax * b * b < (4 * 64 * g) ** 2 * ell:
            dmax *= 2
        if dmax > g:
            assert g * b * b < (4 * 64 * g) ** 2 * ell
            truncations += 1
            continue
        for side in (1, -1):
            for trial in range(20):
                if trial == 0:
                    runs = [(b + 1, side), (g - b - 1, 0)]
                elif trial == 1:
                    runs = [(g, side)]
                else:
                    cut = sorted(set(rng.randrange(1, g) for _ in range(60)))
                    runs = [(z - a, rng.choice([-1, 0, 1]))
                            for a, z in zip([0] + cut, cut + [g])]
                score = sum(length * s for length, s in runs)
                if abs(score) <= b:
                    continue
                sign = 1 if score > 0 else -1
                d = 2
                qualifying = []
                while d <= dmax:
                    number = count_hits(runs, d, ell, sign)
                    denominator_sq = (8 * 64) ** 2 * ell ** 3 * d
                    k = 1 + isqrt((b * b - 1) // denominator_sq)
                    assert (k - 1) ** 2 * denominator_sq < b * b <= k * k * denominator_sq
                    if number >= k:
                        qualifying.append((d, k))
                    d *= 2
                assert qualifying and qualifying[0][1] <= g // qualifying[0][0]
                checked += 1
    assert checked > 90 and truncations == 1
    return checked, truncations


def check_coded_transpose(rng):
    """Check scans and their literal transposes over two distinct extensions of Z/4."""
    ring = LocalRing(2, 2, [1, 1, 1, 1])
    code = LocalRing(2, 2, [1, 1])
    points = [code.zero, code.one, code.basis[1], code.add(code.one, code.basis[1])]
    n, axes = 256, tuple(range(8))
    blocks = [axes[i:i + 2] for i in range(0, len(axes), 2)]

    def random_unit():
        v = tuple(rng.randrange(4) for _ in range(4))
        return v if ring.unit(v) else ring.add(v, ring.one)

    mats = []
    for i in axes:
        a = [[random_unit(), random_unit()], [ring.zero, random_unit()]]
        if i % 2:
            a.reverse()
        if i % 3:
            a = [row[::-1] for row in a]
        mats.append(a)

    def factors(data, selected, adjoint):
        for axis in selected:
            step = 1 << axis
            mat = mats[axis]
            output = [ring.zero] * n
            for lo in range(n):
                if lo & step:
                    continue
                hi = lo + step
                for i, x in enumerate((lo, hi)):
                    if adjoint:
                        output[x] = ring.add(ring.adjoint_mul(mat[0][i], data[lo]),
                                             ring.adjoint_mul(mat[1][i], data[hi]))
                    else:
                        output[x] = ring.add(ring.mul(mat[i][0], data[lo]),
                                             ring.mul(mat[i][1], data[hi]))
            data = output
        return data

    def draw():
        return [tuple(rng.randrange(4) for _ in range(ring.rank)) for _ in range(n)]

    checks = 0
    for bit in (0, 1):
        hits = [[j for j, segment in enumerate(blocks)
                 if all((x >> i) & 1 == bit for i in segment)] for x in range(n)]
        for k in (2, 3, 4):
            # For each available j, encode k base coordinates into the two basis
            # coordinates of R'. Matrix rows below are ordinary Z/4 scalars.
            enc = [[code.power(z, i) for i in range(k)] for z in points]
            maps = {}
            for success in hits:
                use = tuple(success[:k])
                if len(use) < k or use in maps:
                    continue
                inv = code.matrix_inverse([enc[j] for j in use])
                maps[use] = [[[code.mul(inv[i][b], d)[0] for d in code.basis]
                              for b in range(k)] for i in range(k)]
            targets = [x for x in range(n) if len(hits[x]) >= k]
            for adjoint in (False, True):
                orig = [draw() for _ in range(k)]
                dual = [draw() for _ in range(k)]
                recovered = [[ring.zero] * n for _ in range(k)]
                returned = [[ring.zero] * n for _ in range(k)]
                for j, segment in enumerate(blocks):
                    rest = tuple(a for a in axes if a not in segment)
                    for u in range(code.rank):
                        # Forward. A scan covers only the two prescribed factors first.
                        data = [ring.sum(ring.scale(enc[j][i][u], orig[i][x])
                                         for i in range(k)) for x in range(n)]
                        partial = factors(data, segment, adjoint)
                        keep = [y if j in hits[x] else ring.zero for x, y in enumerate(partial)]
                        result = factors(keep, rest, adjoint)
                        # Accumulate the row-wise decoder and its transpose together.
                        cotangent = [ring.zero] * n
                        for x in targets:
                            use = tuple(hits[x][:k])
                            if j not in use:
                                continue
                            b = use.index(j)
                            for i in range(k):
                                w = maps[use][i][b][u]
                                recovered[i][x] = ring.add(recovered[i][x], ring.scale(w, result[x]))
                                cotangent[x] = ring.add(cotangent[x], ring.scale(w, dual[i][x]))
                        # The actual adjoint of the scan, including its row mask.
                        cotangent = factors(cotangent, rest[::-1], not adjoint)
                        keep = [y if j in hits[x] else ring.zero for x, y in enumerate(cotangent)]
                        cotangent = factors(keep, segment[::-1], not adjoint)
                        for i in range(k):
                            for x in range(n):
                                val = ring.scale(enc[j][i][u], cotangent[x])
                                returned[i][x] = ring.add(returned[i][x], val)
                for i in range(k):
                    forward = factors(orig[i], axes, adjoint)
                    assert recovered[i] == [v if len(hits[x]) >= k else ring.zero
                                            for x, v in enumerate(forward)]
                    projected = [v if len(hits[x]) >= k else ring.zero
                                 for x, v in enumerate(dual[i])]
                    assert returned[i] == factors(projected, axes[::-1], not adjoint)
                    checks += 1
    return checks
