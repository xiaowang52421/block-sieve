"""Exact short-leg prototype (D1, D6--D8).
Python big integers evaluate the ordinary polynomial product. They do not
provide the packed complexity proof in D2--D5. One-based mass coordinates.
"""
from collections import Counter
from math import isqrt
from random import Random

from labels import FixedLog


def ceil_div(a, b):
    return -((-a) // b)


def dot(x, y):
    return x[0]*y[0] + x[1]*y[1]


def cross(x, y):
    return x[0]*y[1] - x[1]*y[0]


def reduce_basis(v, w):
    while True:
        vv = dot(v, v)
        q = (2*dot(v, w)+vv) // (2*vv)
        w = (w[0]-q*v[0], w[1]-q*v[1])
        if 4*dot(w, w) >= 3*vv:
            return (v, w) if cross(v, w) > 0 else (v, (-w[0], -w[1]))
        v, w = w, v


def strip(n, width, z, left, size, stats):
    # Square coordinates multiplied by size * (w+e) * z * left^3.
    den = z*left**3
    low = width*left**2
    band = low + n*size**2
    length = size*band
    offset = (0, size*(low-n*left**2))
    v, w = reduce_basis((band, size*n*left), (0, size*den))
    det = cross(v, w)
    ends = [cross(v, (a-offset[0], b-offset[1]))
            for a in (0, length) for b in (0, length)]
    stats["strips"] += 1
    for j in range(ceil_div(min(ends), det), max(ends)//det + 1):
        stats["lines"] += 1
        start = (offset[0]+j*w[0], offset[1]+j*w[1])
        # First coordinate is half-open, second is closed.
        limits = []
        for p, step, upper in zip(start, v, (length-1, length)):
            if step > 0:
                limits.append((ceil_div(-p, step), (upper-p)//step))
            elif step < 0:
                limits.append((ceil_div(p-upper, -step), p//(-step)))
            elif not 0 <= p <= upper:
                break
        else:
            for i in range(max(x for x, _ in limits), min(y for _, y in limits)+1):
                dx, rem = divmod(start[0]+i*v[0], band)
                assert rem == 0 and 0 <= dx < size
                c, rem = divmod(start[1]+i*v[1]-offset[1]-dx*size*n*left,
                                size*den)
                assert rem == 0
                stats["points"] += 1
                yield left+dx, c


def candidates(n, width, z, first, last, stats):
    block = max(1, isqrt(isqrt(isqrt(n))))
    for i in range(first, last+1, block):
        for a, c in strip(n, width, z, i, min(block, last+1-i), stats):
            v = a*c*z
            if n-width < v <= n:
                stats["in_window"] += 1
                yield a, c


def packed_product(a, b, modulus):
    # Reference evaluation of D6 only, with no sign or roundoff.
    size = len(a)+len(b)-1
    slot = (min(len(a), len(b))*(modulus-1)**2).bit_length()
    width = (slot+7)//8
    def encode(vec):
        return int.from_bytes(b"".join(x.to_bytes(width, "little") for x in vec),
                              "little")
    raw = (encode(a)*encode(b)).to_bytes(width*size, "little")
    return [int.from_bytes(raw[i:i+width], "little") % modulus
            for i in range(0, len(raw), width)]


def short_cube(n, cap, f, g, modulus, scale, stats):
    m = isqrt(n)
    if not (1 <= cap <= m and len(f) == len(g) == m+1 and modulus >= 2
            and scale >= 1):
        raise ValueError("Invalid size, cap, scale or coefficient modulus")
    ans = [0]*(m+1)
    split = m//cap
    log = FixedLog(n*cap)
    ordinary = [0]+[log.upper(a, m, scale) for a in range(1, m+1)]
    short = [0]+[log.upper(z*m*m, n, scale) for z in range(1, cap+1)]
    width = min(n, ceil_div(8*n, scale))

    def whole(box):
        val = sum(f[i] for i in box[0])*sum(g[i] for i in box[1])
        for j in box[2]:
            ans[j] += val

    for leg in range(3):
        a, c = [k for k in range(3) if k != leg]
        lower = [cap+1 if k < leg else 1 for k in range(3)]
        upper = [cap if k == leg else m for k in range(3)]
        for k in (a, c):
            box = [range(u, v+1) for u, v in zip(lower, upper)]
            box[k] = range(lower[k], split+1)
            whole(box)
            lower[k] = max(lower[k], split+1)
        box = [range(u, v+1) for u, v in zip(lower, upper)]
        if not all(box):
            continue
        labels = [short if j == leg else ordinary for j in range(3)]
        # Use actual minimum and maximum, allowing harmless equal bucket IDs.
        least = [min(L[i] for i in B) for B, L in zip(box, labels)]
        poly = []
        for k, data in enumerate((f, g)):
            L = labels[k]
            v = [0]*(1+max(L[i] for i in box[k])-least[k])
            for i in box[k]:
                j = L[i]-least[k]
                v[j] = (v[j]+data[i]) % modulus
            poly.append(v)
        zsum = packed_product(*poly, modulus)
        for i in range(1, len(zsum)):
            zsum[i] = (zsum[i]+zsum[i-1]) % modulus
        for t in box[2]:
            pos = min(len(zsum)-1, -labels[2][t]-least[0]-least[1])
            if pos >= 0:
                ans[t] += zsum[pos]
        for z in box[leg]:
            for x, y in candidates(n, width, z, lower[a], upper[a], stats):
                if y not in box[c]:
                    continue
                if ordinary[x]+ordinary[y]+short[z] > 0:
                    v = [0]*3
                    v[leg], v[a], v[c] = z, x, y
                    ans[v[2]] += f[v[0]]*g[v[1]]
                    stats[f"correction_leg_{leg}"] += 1
    return [v % modulus for v in ans]


def reference(n, cap, f, g, modulus):
    m = isqrt(n)
    out = [0]*(m+2)
    for i in range(1, m+1):
        for j in range(1, m+1):
            t = min(n//(i*j), m if min(i, j) <= cap else cap)
            val = f[i]*g[j]
            out[1] += val
            out[t+1] -= val
    for i in range(1, m+1):
        out[i] = (out[i-1]+out[i]) % modulus
    return out[:-1]


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(251217)
    stats = Counter()
    for m in [2, 3, 4, 5, 9, 13, 18, 29, 43, 64, 79, 100, 173, 217, 320]:
        for modulus in [2, 9, 60, 257, 998244353]:
            for i, cap in enumerate(dict.fromkeys((1, min(3, m), isqrt(m),
                                                  m//2, m))):
                n = m*m+rng.choice([0, 1, m, 2*m, rng.randrange(2*m+1)])
                f, g = ([0]+[rng.randrange(modulus) for _ in range(m)]
                        for _ in range(2))
                u = cap.bit_length()
                scale = (max(1, m//3), m, m*u, m*u*u, 2*m+1)[i]
                got = short_cube(n, cap, f, g, modulus, scale, stats)
                assert got == reference(n, cap, f, g, modulus), (n, cap, modulus)
                stats["small_tables"] += 1
                stats["outputs"] += m

    for m in [11, 31, 101, 347, 1007, 9991, 40960]:
        for _ in range(10):
            n = m*m+rng.randint(0, 2*m)
            width = max(1, m//rng.randrange(1, 20))
            z = rng.randrange(1, isqrt(m)+1)
            first = max(1, m//(z+1))
            got = sorted(candidates(n, width, z, first, m, stats))
            want = [(x, y) for x in range(first, m+1)
                    for y in range((n-width)//(z*x)+1, n//(z*x)+1)]
            assert got == want, (m, width, z)
            stats["window_checks"] += 1
    # Stress a block near the central divisor of large n with actual integer bounds.
    for h in (30, 60, 90, 150):
        m = 2**h+123
        n = m*m+2*m
        for z in (1, 2, 47, 239):
            first = m//z-73
            width = 5*m//11
            got = sorted(candidates(n, width, z, first, first+500, stats))
            want = [(x, y) for x in range(first, first+501)
                    for y in range((n-width)//(z*x)+1, n//(z*x)+1)]
            assert got == want
            stats["wide_integer_checks"] += 1
    assert all(stats[f"correction_leg_{i}"] > 0 for i in range(3))
    print("PASS exact small-leg cube, integer lattice enumeration")
    for k in sorted(stats):
        print(k, stats[k])


if __name__ == "__main__":
    run()

