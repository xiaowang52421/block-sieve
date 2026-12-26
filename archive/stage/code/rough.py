"""Finite verification of the rough/smooth window in E2--E6.
Uses folded.DivisorPackets from the original study, in all three orientations.
Cache entries are constructed on demand. This is not a timed word RAM.
"""
from collections import Counter, defaultdict
from itertools import product
from math import isqrt, prod
from random import Random

from folded import DivisorPackets, divisors, factored_interval, pack, sieve, unpack
from labels import FixedLog


def digit_shape(factors, capacity):
    nums, widths, omega = [1], [1], [0]
    depth = 0
    for i, (p, e) in enumerate(factors, 1):
        nums.append(nums[-1]*p**e)
        widths.append(widths[-1]*(e+1))
        omega = [x+h for h in range(e+1) for x in omega]
        if widths[-1] <= capacity:
            depth = i
    return nums, widths, omega, depth


def coarse_divisors(rough, lo, hi, log, stats):
    if lo > hi:
        return []
    cnt = sum(e for _, e in rough)
    scale = 32*(cnt+1)
    headers = [log.upper(p, 1, scale) for p, _ in rough]
    a = log.upper(lo, 1, scale)-scale//8
    b = log.upper(hi, 1, scale)+scale//8
    # One table over the exponent tuples and small binary-log headers.
    keys = product(*(range(e+1) for _, e in rough))
    possible = [key for key in keys if a <= sum(x*y for x, y in zip(key, headers)) <= b]
    stats["coarse_candidates"] += len(possible)
    vals = [prod(p**j for (p, _), j in zip(rough, key)) for key in possible]
    out = sorted(i for i in vals if lo <= i <= hi)
    assert out == sorted(i for i in divisors(rough) if lo <= i <= hi)
    return out


def local_product(omega, x, y, tx, ty, tz, modulus, center, tagged):
    D = len(omega)
    weights = [modulus**w for w in omega]
    bits = (D*max(weights)**2*modulus**2).bit_length()
    lhs, rhs = defaultdict(int), defaultdict(int)
    for i, weight in enumerate(weights):
        lhs[tx[i]] += (x[i]*weight) << (bits*i)
        rhs[ty[i]] += (y[i]*weight) << (bits*i)
    out = [0]*D
    for u, a in lhs.items():
        for v, b in rhs.items():
            if not a or not b:
                continue
            dut = a*b
            for i, val in enumerate(unpack(dut, bits, D)):
                k = D-1-i
                total = center+((u+v+tz[k]-center) % 16)
                coef, rem = divmod(val, weights[i])
                assert rem == 0
                if not tagged or total > 0:
                    out[k] = (out[k]+coef) % modulus
    return out


def portion(n, width, cap, A, scale, vecs, modulus, capacity, tagged, stats):
    m = isqrt(n)
    log = FixedLog(n*cap)
    labels = [0]+[log.upper(x, m, scale) for x in range(1, A+1)]
    small = [0]+[log.upper(z*m*m, n, scale) for z in range(1, cap+1)]
    low = m//cap+1
    fac = sieve(m)
    primes = [i for i in range(2, m+1) if fac[i] == [(i, 1)]]
    f, g, zdata = vecs
    def mask(f):
        return [a if i >= low else 0 for i, a in enumerate(f)]
    bags = [DivisorPackets(fac, capacity, mask(x), mask(x),
                           labels, labels, modulus, stats) for x in (f, g)]
    shortout = [0]*(cap+1)
    seen = set()
    for val, factors in factored_interval(n-width+1, n, primes):
        smooth = [(p, e) for p, e in factors if p <= cap]
        rough = [(p, e) for p, e in factors if p > cap]
        nums, widths, omega, h = digit_shape(smooth, capacity)
        s = nums[-1]
        r = val//s
        center = log.upper(val, n, scale)-2
        D, B = len(omega), widths[h]
        uu = divisors(smooth)
        high = divisors(smooth[h:])
        smalltags = [small[x] % 16 if x <= cap else 0 for x in uu]
        shortvec = [zdata[x] if x <= cap else 0 for x in uu]
        lower = (low+s-1)//s
        for d in coarse_divisors(rough, lower, A, log, stats):
            e = r//d
            if not lower <= e <= A:
                continue
            stats["rough_splits"] += 1
            stats["smooth_slots"] += D
            stats["max_smooth"] = max(stats["max_smooth"], D)
            for a in uu:
                pair = d*a, val//(d*a)
                assert pair not in seen and prod(pair) == val
                seen.add(pair)
            vectors, tags = [], []
            for packet, base in zip(bags, (d, e)):
                v, t = [], []
                for part in high:
                    data = packet.fetch(smooth, nums, widths, h, base*part)
                    v.extend(unpack(data[0], packet.width, B))
                    t.extend(unpack(data[2], packet.width, B))
                vectors.append(v)
                tags.append(t)
            vectors.append(shortvec)
            tags.append(smalltags)
            for index in range(3):
                left, right = (index+1) % 3, (index+2) % 3
                ans = local_product(omega, vectors[left], vectors[right],
                                    tags[left], tags[right], tags[index],
                                    modulus, center, tagged)
                if index == 2:
                    for x, w in zip(uu, ans):
                        if x <= cap:
                            shortout[x] += w
                else:
                    packet, base = bags[index], (d, e)[index]
                    for j, part in enumerate(high):
                        block = pack(ans[B*j:B*(j+1)], packet.width)
                        packet.scatter(smooth, nums, widths, h, base*part, block)
    got = [bag.collect() for bag in bags]+[[w % modulus for w in shortout]]
    for v in got[:2]:
        v[:low] = [0]*min(low, len(v))
    stats["injection_keys"] += len(seen)
    # Independent reference uses a pair scan and a quotient interval for z.
    check = [[0]*len(w) for w in vecs]
    for i in range(low, A+1):
        for j in range(low, A+1):
            for z in range((n-width)//(i*j)+1, min(cap, n//(i*j))+1):
                if tagged and labels[i]+labels[j]+small[z] <= 0:
                    continue
                check[0][i] += g[j]*zdata[z]
                check[1][j] += f[i]*zdata[z]
                check[2][z] += f[i]*g[j]
                stats["reference_triples"] += 1
    assert got == [[w % modulus for w in l] for l in check]
    stats["outputs"] += 2*A+cap
    stats["windows"] += 1


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(11109)
    stats = Counter()
    for m in (14, 20, 29, 59, 110, 129, 173, 192, 256, 325, 512):
        for j, mod in enumerate((2, 4, 15, 17, 998244353)):
            cap = min(m, (5, 7, 9, 13, 19)[j])
            A = m*(2+j % 3)//4
            n = m*m+rng.randint(0, 2*m)
            width = (j+1)*m
            vecs = [[0]+[rng.randrange(mod) for _ in range(k)]
                    for k in (A, A, cap)]
            for tagged in (False, True):
                portion(n, width, cap, A, m//2+1, vecs, mod,
                        (1, 4, 10, 24, 32)[j], tagged, stats)
    assert stats["injection_keys"] == stats["smooth_slots"]
    assert all(stats[k] for k in ("reference_triples", "split packets",
                                  "full packets", "zero packets"))
    print("PASS rough/smooth split, degree carries, reverse aggregation")
    for k in sorted(stats):
        print(k, stats[k])


if __name__ == "__main__":
    run()

