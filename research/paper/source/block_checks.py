"""Finite exact checks for the spectral scalar, transpose, correction and quotient table."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate
from math import isqrt


def ceiling_label(x, y, m):
    """Exact ceil(m log_2(x/y)+1/2), via integer comparisons."""
    a, b = 2 * x ** (2 * m), y ** (2 * m)
    z = a.bit_length() - b.bit_length()
    if (b << max(z, 0)) < (a << max(-z, 0)):
        z += 1
    return (z + 1) // 2


def labels(n, resolution):
    m = isqrt(n)
    h = m.bit_length()
    a = [0] + [ceiling_label(i, 1, resolution) for i in range(1, m + 1)]
    c = [0] + [2 * h * resolution + ceiling_label(i, n, resolution) for i in range(1, m + 1)]
    for row in (a[1:], c[1:]):
        counts = Counter(v // resolution for v in row)
        assert min(counts) >= 0 and max(counts) <= h + 2
        assert all(count <= 2 ** (j + 1) for j, count in counts.items())
    return a, c


@lru_cache(maxsize=None)
def factors(n):
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            out.append((p, a))
        p += 1
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def ordered_divisors(f):
    ds = [1]
    for p, a in f:
        ds = [d * p ** i for i in range(a + 1) for d in ds]
    return ds


def omega(d):
    return sum(a for _, a in factors(d))


class Packets:
    """Simulates prefix concatenations exactly, with scalar tuple entries for clarity."""
    def __init__(self, m, cap, data):
        self.m = m
        self.cap = cap
        self.tables = {}
        self.program = []
        self.splits = 0
        for j in range(1, m + 1):
            self.tables[j, 0] = (data[j],)
            size = 1
            for i, (p, a) in enumerate(factors(j), 1):
                size *= a + 1
                if size > cap:
                    break
                children = [(j // p ** (a - s), i - 1) for s in range(a + 1)]
                self.tables[j, i] = sum((self.tables[c] for c in children), ())
                self.program.append(((j, i), children))
        self.outputs = {key: [0] * len(row) for key, row in self.tables.items()}

    def gather(self, v):
        fs = factors(v)
        bases, widths = [1], [1]
        for p, a in fs:
            if widths[-1] * (1 + a) > self.cap:
                break
            bases.append(bases[-1] * p ** a)
            widths.append(widths[-1] * (a + 1))
        h = len(widths) - 1
        rows, targets = [], []

        def visit(i, c):
            if c > self.m:
                rows.extend([None] * widths[i])
            elif c * bases[i] <= self.m:
                key = c * bases[i], i
                targets.append((len(rows), key))
                rows.extend(self.tables[key])
            else:
                self.splits += 1
                p, a = fs[i - 1]
                for e in range(a + 1):
                    visit(i - 1, c * p ** e)

        for c in ordered_divisors(fs[h:]):
            visit(h, c)
        return rows, targets

    def scatter(self, values, targets):
        for start, key in targets:
            out = self.outputs[key]
            for i in range(len(out)):
                out[i] += values[start + i]

    def finish(self):
        for key, children in reversed(self.program):
            at = 0
            for child in children:
                for i in range(len(self.outputs[child])):
                    self.outputs[child][i] += self.outputs[key][at]
                    at += 1
            assert at == len(self.outputs[key])
        return [0] + [self.outputs[j, 0][0] for j in range(1, self.m + 1)]


def window_sum(n, f, g, a, c, cap, modu, resolution):
    """Use a sparse ordinary product for small finite tests, with the exact monomial indices."""
    m = isqrt(n)
    offset = 2 * m.bit_length() * resolution
    table = Packets(m, cap, [(f[t], g[t], a[t] % 64, c[t] % 64) for t in range(m + 1)])
    window = (8 * n + resolution - 1) // resolution
    carry_rejected = 0
    oracle = [0] * (m + 1)
    for v in range(n - window + 1, n + 1):
        rows, targets = table.gather(v)
        ds = ordered_divisors(factors(v))
        assert rows == [(f[d], g[d], a[d] % 64, c[d] % 64) if d <= m else None for d in ds]
        om = [omega(d) for d in ds]
        width = 1 + 2 * omega(v)
        polys = defaultdict(int)
        for j, row in enumerate(rows):
            if row is None:
                continue
            for k, other in enumerate(rows):
                if other is None:
                    continue
                exponent = (j + k) * width + om[j] + om[k]
                # Combine label classes with equal sum. The two individual classes
                # remain independent inputs of the ordinary product.
                polys[(row[2] + other[2]) % 64, exponent] += row[0] * other[1]
                if j + k < len(ds):
                    carry = om[j] + om[k] != om[j + k]
                    assert carry == (ds[j] * ds[k] != ds[j + k])
                    carry_rejected += int(carry)
                if v % (ds[j] * ds[k]) == 0:
                    t = v // (ds[j] * ds[k])
                    if t <= m:
                        delta = a[ds[j]] + a[ds[k]] + c[t] - offset
                        assert -26 < delta <= 6
                        if delta > 0:
                            oracle[t] += row[0] * other[1]
        correction = [0] * len(ds)
        for i, row in enumerate(rows):
            if row is None:
                continue
            u = len(ds) - 1 - i
            assert ds[u] * ds[i] == v
            exponent = width * u + om[u]
            correction[i] = sum(polys.get(((B + offset - row[3]) % 64, exponent), 0)
                                for B in range(1, 7))
        table.scatter(correction, targets)
    answer = table.finish()
    assert answer == oracle
    return [x % modu for x in answer], table.splits, carry_rejected


def outside(n, values_f, values_g, f, g, cap, modu):
    m = isqrt(n)
    table = Packets(m, cap, [(f[t], g[t]) for t in range(m + 1)])
    prod_fg = [0] * (m + 1)
    for k in range(1, m + 1):
        rows, targets = table.gather(k)
        d = ordered_divisors(factors(k))
        assert all(u * v == k for u, v in zip(d, reversed(d)))
        prod_fg[k] = sum(a[0] * b[1] for a, b in zip(rows, reversed(rows)))
        f_weight = (values_f[n // k] - values_f[m]) % modu
        g_weight = (values_g[n // k] - values_g[m]) % modu
        table.scatter([u * g_weight + v * f_weight for u, v in reversed(rows)], targets)
    assert table.splits == 0
    return list(accumulate(prod_fg)), table.finish()


def spectral(n, f, g, a, c, ring, omega_root, resolution):
    """Compute the adjoint by transposing multiplication matrices over the base, not E."""
    m, h = isqrt(n), isqrt(n).bit_length()
    e, width = ring.rank, 35
    r = (32 * resolution + e * width - 1) // (e * width)
    assert 32 * resolution <= e * width * r <= 33 * resolution
    base0, base1 = (e + 2) // 3, (r + 2) // 3
    step = base0 * base1
    powers = [ring.power(omega_root, i) for i in range(width)]

    def digits(label):
        j, rem = divmod(label, resolution)
        z, rem = divmod(rem, step)
        u, b = divmod(rem, base0)
        assert 3 * b < e and 3 * u < r and 3 * z < width
        return j, u, b, z

    loc_a, loc_c = list(map(digits, a[1:])), list(map(digits, c[1:]))
    assert max(d[3] for d in loc_a + loc_c) >= 2
    modulus = ring.modulus
    width_inv = pow(width, -1, modulus)
    result = [0] * (m + 1)
    num_segments = 0
    for j in range(2 * h - 2, 2 * h + 1):
        signatures = [tuple(max(0, min(width, ((2 * h - j) * resolution - base0 * u - i) // step + 1))
                            for i in range(e)) for u in range(r)]
        num_segments = max(num_segments, 1 + sum(x != y for x, y in zip(signatures, signatures[1:])))
        assert num_segments <= 29

    for k in range(width):
        def power_sums(d):
            z = powers[-k % width]
            total = ring.zero
            curr = ring.one
            for bit in bin(d)[2:]:
                total = ring.add(total, ring.mul(total, curr))
                curr = ring.mul(curr, curr)
                if bit == "1":
                    total = ring.add(total, curr)
                    curr = ring.mul(curr, z)
            return total

        @lru_cache(maxsize=None)
        def weight(u, j):
            if j > 2 * h:
                return ring.zero
            if j <= 2 * h - 3:
                return tuple(int(k == 0) for _ in range(e))
            lengths = [max(0, min(width, 1 + ((2 * h - j) * resolution - base0 * u - i) // step))
                       for i in range(e)]
            drows = [power_sums(d) for d in lengths]
            # Independently compare the geometric recurrence to direct summation.
            assert all(row == ring.sum(powers[-k * a % width] for a in range(d))
                       for row, d in zip(drows, lengths))
            return tuple(sum(ring.mul(v, row)[i] for i, row in enumerate(drows))
                         * width_inv % modulus for v in ring.basis)

        def forward(data):
            out = {}
            for x, (j, u, b, z) in enumerate(loc_a, 1):
                mon = ring.mul(powers[k * z % width], ring.basis[b])
                out[u, j] = ring.add(out.get((u, j), ring.zero), ring.scale(data[x], mon))
            return out

        fk, gk = forward(f), forward(g)
        fg = {}
        for (u, j), v1 in fk.items():
            for (u2, j2), v2 in gk.items():
                key = (u + u2, j + j2)
                fg[key] = ring.add(fg.get(key, ring.zero), ring.mul(v1, v2))
        adjoint = {}
        for j0, u0, _, _ in loc_c:
            if (u0, j0) in adjoint:
                continue
            adjoint[u0, j0] = ring.sum(ring.adjoint_mul(val, weight(u + u0, j + j0))
                                       for (u, j), val in fg.items() if u + u0 < r)
        for t, (j, u, b, z) in enumerate(loc_c, 1):
            block = ring.adjoint_mul(powers[k * z % width], adjoint[u, j])
            result[t] = (result[t] + block[b]) % modulus
    offset = 2 * h * resolution
    for t in range(1, m + 1):
        expected = sum(f[i] * g[j] for i in range(1, m + 1) for j in range(1, m + 1)
                       if a[i] + a[j] + c[t] <= offset)
        assert result[t] == expected % modulus
    return result, num_segments


def check_full(n, cap, rng, ring, w, input_modulus, resolution):
    m, b = isqrt(n), ring.modulus
    values_f = [0] + [rng.randrange(input_modulus) for _ in range(n)]
    values_g = [0] + [rng.randrange(input_modulus) for _ in range(n)]
    pref_f = list(accumulate(values_f))
    pref_g = list(accumulate(values_g))
    domain = sorted({n // i for i in range(1, n + 1)})
    assert all(n // (n // x) == x for x in domain)
    f_table = {0: 0, **{x: pref_f[x] % b for x in domain}}
    g_table = {0: 0, **{x: pref_g[x] % b for x in domain}}
    f = [0] + [(f_table[i] - f_table[i - 1]) % b for i in range(1, m + 1)]
    g = [0] + [(g_table[i] - g_table[i - 1]) % b for i in range(1, m + 1)]
    a, c = labels(n, resolution)
    first, segments = spectral(n, f, g, a, c, ring, w, resolution)
    correction, splits, carries = window_sum(n, f, g, a, c, cap, b, resolution)
    upper, side = outside(n, f_table, g_table, f, g, cap, b)
    residues = []
    for t in domain:
        q = n // t
        result = first[t] + correction[t] + side[t] if t <= m else upper[q]
        expected = sum(values_f[x] * pref_g[q // x] for x in range(1, q + 1))
        assert result % b == expected % b
        residues.append((result % b, expected % input_modulus))
    return residues, splits, carries, segments
