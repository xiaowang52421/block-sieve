"""Checks specific to the finite-local-ring derivation in Appendix A."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

from algebra import LocalRing, transpose


def residue_points(ring, count):
    assert count <= ring.p ** ring.rank
    return [tuple((i // ring.p ** j) % ring.p for j in range(ring.rank))
            for i in range(count)]


def check_prediction(rng, p, nu):
    """Compute check rows, true spectral correction, and the return to ordinary coordinates."""
    if p == 3:
        ring = LocalRing(3, nu, [1, 0])
        lam, m = 2, 3
        zeta = ring.scalar(-1)
    else:
        ring = LocalRing(2, nu, [1, 0, 0, 1, 0, 0])
        lam, m = 3, 2
        zeta = ring.power(ring.basis[1], 3)
    # Narrow windows exercise nonempty exceptional sets at small dimensions.
    lo, hi = 1, (lam - 1) * m - 1
    digits = list(product(range(lam), repeat=m))
    w = len(digits)
    exp = p ** ((nu + lam - 3) // (lam - 1) * (lam - 1))
    assert exp % lam == 1

    def phase(power):
        return ring.power(zeta, power % lam)

    def polynomial_count(c, beta):
        # Coefficients of the truncated integer binomial series at c-lo.
        coeff = 1
        total = ring.zero
        delta = ring.sub(zeta, ring.one)
        for i in range(hi - lo + 1):
            total = ring.add(total, ring.scale(coeff, ring.power(delta, i)))
            coeff = coeff * (c - lo - i) // (i + 1)
        return ring.mul(phase(lo - sum(beta)), total)

    multipliers = []
    exceptional = []
    for k in digits:
        z = phase(sum(k))
        row, bad = [], []
        for i, beta in enumerate(digits):
            count = sum((x + y) % lam for x, y in zip(k, beta))
            pred = polynomial_count(count, beta)
            if lo <= count <= hi:
                assert pred == z
            powered = ring.power(pred, exp)
            gap = ring.sub(powered, z)
            assert gap == ring.zero or ring.unit(gap)
            if gap != ring.zero:
                bad.append(i)
            row.append(powered)
        multipliers.append(row)
        exceptional.append(bad)
    s = max(map(len, exceptional))
    assert 0 < s < w and len(set(map(tuple, exceptional))) > 1

    # Check that bad predictions congruent to z mod p are removed by the fixed power.
    for z in [phase(i) for i in range(lam)]:
        for _ in range(20):
            u = tuple(rng.randrange(ring.modulus) for _ in range(ring.rank))
            assert ring.power(ring.add(z, ring.scale(p, u)), exp) == z

    dft = [[phase(sum(i * j for i, j in zip(a, b))) for b in digits] for a in digits]
    inv = ring.matrix_inverse(dft)
    values = [[tuple(rng.randrange(ring.modulus) for _ in range(ring.rank))
               for j in digits] for i in digits]

    def predict(data):
        freq = ring.matmul(data, dft)
        out = [[ring.mul(x, multipliers[j][i]) for j, x in enumerate(row)]
               for i, row in enumerate(freq)]
        return ring.matmul(out, inv)

    y = predict(values)
    points = residue_points(ring, w)
    checks = [[ring.power(x, i) for x in points] for i in range(s)]
    hy = ring.product(checks, y, dft)
    hx = ring.product(checks, values, dft)
    a, za = [[ring.zero] * w for _ in range(s)], [[ring.zero] * w for _ in range(s)]
    for j, bad in enumerate(exceptional):
        z = phase(sum(digits[j]))
        if not bad:
            continue
        reduced = [[checks[i][k] for k in bad] for i in range(len(bad))]
        erasures = [[ring.sub(hy[i][j], ring.mul(z, hx[i][j]))] for i in range(len(bad))]
        right = ring.matrix_inverse(reduced)
        gaps = ring.matmul(right, erasures)
        exact = [[ring.mul(g[0], ring.inverse(ring.sub(multipliers[j][i], z)))]
                 for i, g in zip(bad, gaps)]
        for i, v in enumerate(ring.matmul(transpose(right), exact)):
            a[i][j] = v[0]
            za[i][j] = ring.mul(v[0], z)
    masked = ring.product(transpose(checks), a, inv)
    corrected = ring.product(transpose(checks), za, inv)
    pred = predict(masked)
    reference = ring.matmul([[ring.mul(x, phase(sum(digits[j]))) for j, x in enumerate(row)]
                             for row in ring.matmul(values, dft)], inv)
    for i in range(w):
        for j in range(w):
            actual = ring.add(ring.sub(y[i][j], pred[i][j]), corrected[i][j])
            assert actual == reference[i][j]
    return w * w


def check_matrix_roots(rng):
    count = 0
    for p, degree in ((3, 2), (3, 4), (2, 3), (2, 9)):
        ring = LocalRing(p, 3, [1, 0] if p == 3 else [1, 0, 0, 1, 0, 0])
        rho = ring.primitive(degree)

        def elem():
            return tuple(rng.randrange(ring.modulus) for _ in range(ring.rank))

        terms = 3 if degree < 9 else 2
        for _ in range(4):
            coeff = [[elem() for _ in range(degree)] for _ in range(terms)]
            constant = ring.zero
            for term in coeff:
                value = ring.one
                for x in term:
                    value = ring.mul(value, x)
                constant = ring.add(constant, value)
            indices = list(product(range(degree), repeat=terms))
            data = {idx: elem() for idx in indices}
            result = data.copy()
            for _ in range(degree):
                next_result = {idx: ring.zero for idx in indices}
                for idx, value in result.items():
                    for i in range(terms):
                        dst = list(idx)
                        dst[i] = (dst[i] + 1) % degree
                        dst = tuple(dst)
                        factor = ring.mul(ring.power(rho, sum(idx[:i])), coeff[i][idx[i]])
                        next_result[dst] = ring.add(next_result[dst], ring.mul(factor, value))
                result = next_result
            for idx, x in data.items():
                assert result[idx] == ring.mul(constant, x)
                count += 1
    return count


def check_label_rectangles():
    pairs = 0
    for lam, p, q, length in ((2, 3, 2, 6), (3, 2, 2, 6), (3, 2, 4, 3), (2, 3, 4, 3)):
        modulus = p ** 3
        degree = length // lam
        vals = []
        for distance in range(length + 1):
            val = prod((Fraction(lam * j - distance, lam * j)
                        for j in range(1, degree + 1)), start=Fraction(1))
            vals.append(val.numerator * pow(val.denominator, -1, modulus) % modulus)
        coefficients = []
        for j in range(degree + 1):
            coeff = vals[length - j] - sum(comb(j, t) * v for t, v in enumerate(coefficients))
            coefficients.append(coeff % modulus)
        labels = list(product(range(q), repeat=length))
        accumulated = [[0] * len(labels) for _ in labels]
        for j, value in enumerate(coefficients):
            for positions in combinations(range(length), j):
                for symbols in product(range(q), repeat=j):
                    block = [i for i, row in enumerate(labels)
                             if tuple(row[a] for a in positions) == symbols]
                    for i, k in product(block, repeat=2):
                        accumulated[i][k] += value
        # Partition ordered unequal pairs by first differing bit and preceding common prefix.
        parts = [((a,), (a,), 0) for a in range(q)]
        for step in range(q.bit_length() - 1):
            for base in range(0, q, 2 << step):
                left = tuple(range(base, base + (1 << step)))
                right = tuple(range(base + (1 << step), base + (2 << step)))
                parts.extend([(left, right, 1), (right, left, 1)])
        index = {row: i for i, row in enumerate(labels)}
        for rectangle in product(parts, repeat=length):
            distance = sum(item[2] for item in rectangle)
            if distance % lam == 0:
                continue
            left = list(product(*(item[0] for item in rectangle)))
            right = list(product(*(item[1] for item in rectangle)))
            for v, w in product(left, right):
                assert sum(x != y for x, y in zip(v, w)) == distance
                accumulated[index[v]][index[w]] -= vals[distance]
        for i, row in enumerate(accumulated):
            for j, v in enumerate(row):
                assert v % modulus == int(i == j)
                pairs += 1
    return pairs


def check_degenerate_routing(rng):
    """Use a direction subspace whose restricted pairing has a nontrivial radical."""
    checks = 0
    for lam in (2, 3):
        d = lam + 2
        field = LocalRing(lam, 1, [0])
        units = [tuple(int(i == j) for j in range(d)) for i in range(d)]

        def dot(x, y):
            return sum(a * b for a, b in zip(x, y)) % lam

        def diff(x, y):
            return tuple((a - b) % lam for a, b in zip(x, y))

        def add(x, y):
            return tuple((a + b) % lam for a, b in zip(x, y))

        def scale(c, x):
            return tuple((c * a) % lam for a in x)

        def sample():
            return tuple(rng.randrange(lam) for _ in range(d))

        src, dst = units[:2]
        radical = (0, 0) + (1,) * lam
        dst2 = add(dst, radical)
        assert dot(radical, radical) == dot(radical, dst) == 0
        assert dot(src, dst) == dot(src, dst2) == 0
        assert dot(dst2, dst2) == dot(src, src) == 1
        basis = [dst, radical, src] + units[2:-1]
        dual = transpose([[x[0] for x in row] for row in field.matrix_inverse(
            [[field.scalar(i) for i in row] for row in basis])])
        for i in range(d):
            for j in range(d):
                assert dot(basis[i], dual[j]) == int(i == j)
        for _ in range(500):
            x, y, s, t = (sample() for _ in range(4))
            chosen = rng.choice((dst, dst2))
            first = sum(dot(x, dual[i]) * dot(t, basis[i]) +
                        dot(y, dual[i]) * dot(s, basis[i]) for i in range(2))
            last = sum(dot(x, dual[i]) * dot(t, basis[i]) +
                       dot(y, dual[i]) * dot(s, basis[i]) for i in range(2, d))
            assert (first + last - dot(x, y) - dot(s, t)) % lam == dot(diff(x, s), diff(t, y))
            for a, b, direction in ((x, y, src), (s, t, chosen)):
                av, bv = dot(a, direction), dot(b, direction)
                u = diff(a, scale(av, direction))
                v = diff(b, scale(bv, direction))
                assert dot(a, b) == (av * bv + dot(u, v)) % lam
            assert all(dot(z, src) == 0 for z in basis[:2])
            assert all(dot(z, chosen) == 0 for z in dual[2:])
            checks += 1
    return checks
