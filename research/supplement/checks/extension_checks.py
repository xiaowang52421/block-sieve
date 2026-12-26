"""Independent finite checks for the short-index extension, outside the main-paper archive."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product, combinations_with_replacement
from math import comb, factorial, lcm, prod
from random import Random

from block_checks import factors, omega, ordered_divisors


def smooth(x, bound):
    return prod(p ** a for p, a in factors(x) if p <= bound)


def mu(d):
    pairs = factors(d)
    return 0 if any(a > 1 for _, a in pairs) else (-1) ** len(pairs)


def exact_probability(shifts, labels, primes):
    # Small finite instances permit an independent search for the CRT representative.
    period = lcm(*labels)
    reps = [r for r in range(period) if all((r + i) % s == 0 for i, s in zip(shifts, labels))]
    if not reps:
        return Fraction(0)
    assert len(reps) == 1
    r = reps[0]
    value = Fraction(1, period)
    for p in primes:
        blocked = [t for t in range(p) if any(((r + i) // s + (period // s) * t) % p == 0
                                                for i, s in zip(shifts, labels))]
        value *= Fraction(p - len(blocked), p)
    return value


def event_checks():
    primes, order = (2, 3, 5), 2
    m = prod(p ** (order + 1) for p in primes)
    labels = [d for d in range(1, 5 ** order + 1) if d == smooth(d, 5) and omega(d) <= order]
    # For the full period, calculate actual smooth parts by prime powers directly.
    actual = []
    for q in range(1, m + 8):
        value, d = q, 1
        for p in primes:
            while value % p == 0:
                d *= p
                value //= p
        actual.append(d)
    checked = 0
    nonzero = 0
    for offsets in ((0,), (0, 1), (0, 2), (1, 3), (0, 0, 4), (0, 1, 4), (0, 2, 6), (0, 1, 2, 6)):
        frequencies = Counter(tuple(actual[q + i] for i in offsets) for q in range(m))
        for row in product(labels, repeat=len(offsets)):
            claimed = exact_probability(offsets, row, primes)
            assert claimed * m == frequencies[row], (offsets, row)
            nonzero += int(claimed > 0)
            checked += 1
    assert nonzero and checked > nonzero
    return checked, nonzero


def overlay_checks():
    B, order, delta = 5, 2, 13
    modulus = 1 << 13
    candidates = [d for d in range(1, B ** order + 1)
                  if d == smooth(d, B) and omega(d) <= order]
    hh = {(i, e): (7 ** (i + 2) + e * (43 + i) + i * e ** 2) % modulus
          for e in candidates for i in range(delta)}
    tables = {}
    for d in candidates:
        ds = ordered_divisors(factors(d))
        val = [sum(hh[i, e] * mu(d // e) for e in ds) for i in range(delta)]
        tables[d] = [sum(val[i] for i in range(delta) if (r + i) % d == 0) % modulus
                     for r in range(d)]
    high = 0
    for q in range(1, 301):
        raw = sum(tables[d][q % d] for d in candidates)
        expected, extra = 0, 0
        for i in range(delta):
            s = smooth(q + i, B)
            if omega(s) <= order:
                expected += hh[i, s]
            else:
                high += 1
                for e in candidates:
                    if s % e:
                        continue
                    distinct = len(factors(s // e))
                    signed = sum((-1) ** j * comb(distinct, j)
                                 for j in range(order - omega(e) + 1))
                    extra += signed * hh[i, e]
        assert (raw - extra - expected) % modulus == 0

    # Two split periods, the floor starts, and a truncated roughness weight.
    size, bundle, U, start = 5, 3, 1_000_003, 10_000
    rough = [d for d in ordered_divisors(factors(30)) if len(factors(d)) <= 2]
    def row_piece(j):
        return U // start + (-U * bundle * size * j) // (start * start)

    def col_piece(k, u):
        return (-U * (bundle * k + u)) // (start * start)

    inner = [(u, c, d, a, b) for u in range(bundle) for c in rough for d in candidates
             for a in range(c) for b in range(d)]
    left = [[int((start + bundle * size * j) % c == a and row_piece(j) % d == b)
             for u, c, d, a, b in inner] for j in range(size)]
    right = [[mu(c) * int((a + bundle * k + u) % c == 0) * tables[d][(b + col_piece(k, u)) % d]
              for u, c, d, a, b in inner] for k in range(size)]
    for j, k in product(range(size), repeat=2):
        matmul = sum(a * b for a, b in zip(left[j], right[k])) % modulus
        raw = 0
        for u in range(bundle):
            z = start + bundle * (size * j + k) + u
            q = row_piece(j) + col_piece(k, u)
            assert -8 <= q - U // z <= 0
            weight = sum(mu(c) for c in rough if z % c == 0)
            raw += weight * sum(tables[d][q % d] for d in candidates)
        assert raw % modulus == matmul
    return high, size ** 2


def paths(index, source, levels):
    return [(source >> (levels - j) << (levels - j)) |
            (index & ((1 << (levels - j)) - 1)) for j in range(levels + 1)]


def expectation_checks():
    # Two type-one requests use the same two allowed replicas. Other sources are unique.
    # Enumerate all permutations, replica choices and tags rather than sampling them.
    n, levels, tags = 4, 2, 3
    fall = Counter()
    repeated = Counter()
    losses = []
    for perm in permutations(range(n)):
        for copies in product(range(2), repeat=2):
            fixed = copies + (2, 3)
            routes = [paths(perm[i], fixed[i], levels) for i in range(n)]
            for colors in product(range(tags), repeat=n):
                counts = Counter((j, x) for route in routes for j, x in enumerate(route))
                colored = Counter((j, x, h) for route, h in zip(routes, colors)
                                  for j, x in enumerate(route))
                pairs = 0
                ff = 0
                for where, num in counts.items():
                    fall[where] += num * (num - 1)
                    ff += num * (num - 1)
                for (j, x, _), num in colored.items():
                    repeated[j, x] += num * (num - 1)
                    pairs += num * (num - 1)
                losses.append((perm + copies + colors, ff + 4 * pairs))
    count = factorial(n) * 4 * tags ** n
    assert len(losses) == count
    assert max(fall.values()) <= count and max(repeated.values()) * tags <= count
    initial = Fraction(sum(cost for _, cost in losses), count)
    avg = initial
    for column in range(2 * n + 2):
        parts = defaultdict(list)
        for row in losses:
            parts[row[0][column]].append(row)
        values = {key: Fraction(sum(cost for _, cost in sub), len(sub)) for key, sub in parts.items()}
        key = min(parts, key=lambda k: (values[k], k))
        losses = parts[key]
        assert values[key] <= avg
        avg = values[key]
    assert len(losses) == 1
    return count, str(initial), str(avg)


def joint_conditioning():
    """Compare the complete CRT/prefix/falling-factorial formula with all completions."""
    size, labels, period = 4, (1, 2, 3), 36

    def source(request, s):
        # Delta=L=2. P=1 has two independently chosen replicas, indexed by i.
        i, kind = divmod(request, 2)
        if kind == 1:
            return (3,) if s == 2 else ()
        return (2,) if s == 2 else (0, 1)

    def assign(request, s, plan):
        choices = source(request, s)
        if not choices:
            return None
        return choices[plan[4 + request // 2]] if len(choices) == 2 else choices[0]

    # The Q-dependent request list. Omega(s)>1 is ineligible.
    states = Counter(tuple(s if s in labels else 0 for s in (smooth(q, 3), smooth(q + 1, 3)))
                     for q in range(1, period + 1))
    plans = []
    for perm, copies, tags in product(permutations(range(4)), product(range(2), repeat=2),
                                      product(range(3), repeat=4)):
        plan = perm + copies + tags
        weighted_cost = 0
        for state, multiplicity in states.items():
            used = []
            for r in range(size):
                s = state[r // 2]
                if not s:
                    continue
                src = assign(r, s, plan)
                if src is not None:
                    used.append((r, paths(perm[r], src, 2)))
            # k=2,C=5. Multiply the potential by 5 to count with integers.
            for r, path1 in used:
                for t, path2 in used:
                    if r == t:
                        continue
                    shared = sum(a == b for a, b in zip(path1, path2))
                    weighted_cost += multiplicity * shared * (2 + 25 * (tags[r] == tags[t]))
        plans.append((plan, weighted_cost))

    events = Counter()
    for r, t in permutations(range(size), 2):
        for s, w in product(labels, repeat=2):
            x, y = source(r, s), source(t, w)
            if not x or not y:
                continue
            prob = exact_probability((r // 2, t // 2), (s, w), (2, 3))
            if prob:
                events[r, t, x, y] += prob

    def analytic(part):
        fixed = len(part)
        unused = [p for p in range(size) if p not in part[:4]]
        total = Fraction(0)
        for (r, t, x, y), probability in events.items():
            if len(x) == 2 and 4 + r // 2 < fixed:
                x = (x[part[4 + r // 2]],)
            if len(y) == 2 and 4 + t // 2 < fixed:
                y = (y[part[4 + t // 2]],)
            identical = (int(part[r + 6] == part[t + 6]) if max(r, t) + 6 < fixed
                         else Fraction(1, 3))
            for shift in (2, 1, 0):
                mask = (1 << shift) - 1
                for vertex in range(size):
                    if any(i < fixed and part[i] & mask != vertex & mask for i in (r, t)):
                        continue
                    missing = int(r >= fixed) + int(t >= fixed)
                    avail = sum((u & mask) == (vertex & mask) for u in unused)
                    if avail < missing:
                        continue
                    end = Fraction(comb(avail, missing), comb(len(unused), missing))
                    first = Fraction(sum((v >> shift) == (vertex >> shift) for v in x), len(x))
                    second = Fraction(sum((v >> shift) == (vertex >> shift) for v in y), len(y))
                    total += probability * end * first * second * (2 + 25 * identical)
        return total

    def brute(rows):
        return Fraction(sum(cost for _, cost in rows), len(rows) * period)

    fixed = ()
    initial = analytic(fixed)
    assert initial == brute(plans)
    cases = 1
    for j in range(10):
        split = defaultdict(list)
        for plan in plans:
            split[plan[0][j]].append(plan)
        options = {key: analytic(fixed + (key,)) for key in split}
        for key, value in options.items():
            assert value == brute(split[key])
            cases += 1
        take = min(options, key=lambda k: (options[k], k))
        fixed += (take,)
        plans = split[take]
    assert len(plans) == 1 and brute(plans) <= initial
    return cases, str(initial / 5), str(brute(plans) / 5)


def check_network(rng, trials=100):
    levels, cap, tagmax, modulus = 6, 3, 5, 169
    size = 1 << levels
    widths = [(cap * (2 * tagmax + 1) ** j).bit_length() for j in range(cap + 1)]
    positions = [sum(widths[:j]) for j in range(cap + 1)]
    mod = 1 << sum(widths)

    def encode(tag, bit):
        return sum((2 * tag + bit) ** j << pos for j, pos in enumerate(positions))

    inverse = {}
    for number in range(cap + 1):
        for values in combinations_with_replacement(range(2, 2 * tagmax + 2), number):
            word = sum(encode(x // 2, x % 2) for x in values)
            assert 0 <= word < mod and word not in inverse
            inverse[word] = values
    stats = Counter()
    for trial in range(trials):
        permutation = rng.sample(range(size), size)
        perm_inv = {u: i for i, u in enumerate(permutation)}
        data = [rng.randrange(modulus) for _ in range(size)]
        gradients = [rng.randrange(modulus) for _ in range(size)]
        active = [i for i in range(size) if rng.randrange(5)]
        # Stress the same source and the final stage, as well as typical random routing.
        targets = {i: (0 if trial % 10 == 0 else rng.randrange(size)) for i in active}
        labels = {i: rng.randint(1, tagmax) for i in active}
        controls = [[0] * size for _ in range(levels + 1)]

        def contribution(i, j):
            bit = (targets[i] >> (levels - j - 1)) & 1 if j < levels else 0
            return encode(labels[i], bit)

        for i in active:
            for j, u in enumerate(paths(permutation[i], targets[i], levels)):
                controls[j][u] += contribution(i, j)
        for layer in controls:
            for i, val in enumerate(layer):
                stats["wrapped"] += int(val >= mod)
                layer[i] %= mod
        # A transmitted descriptor contains just the tag and the predecessor bit.
        arrivals = [[[] for _ in range(size)] for _ in range(levels + 1)]
        edges = [[{} for _ in range(size)] for _ in range(levels + 1)]
        removed = set()
        flagged = set()
        for i in active:
            arrivals[0][permutation[i]].append((labels[i], 0))
        for j in range(levels + 1):
            for u, row in enumerate(arrivals[j]):
                if not row:
                    continue
                assert len(row) <= 2 * cap
                distinct = len(set(tag for tag, _ in row))
                if len(row) > cap or distinct != len(row):
                    stats["overfull"] += int(len(row) > cap)
                    stats["collision"] += int(distinct != len(row))
                    for tag, pred_bit in row:
                        addr = u
                        for stage in range(j - 1, -1, -1):
                            shift = levels - stage - 1
                            addr = (addr & ~(1 << shift)) | (pred_bit << shift)
                            pred_bit, _ = edges[stage][addr][tag]
                            flagged.add((stage, addr, tag))
                        src = perm_inv[addr]
                        assert src not in removed and labels[src] == tag
                        route = paths(permutation[src], targets[src], levels)
                        assert route[j] == u
                        removed.add(src)
                        for stage in range(j + 1, levels + 1):
                            dst = route[stage]
                            controls[stage][dst] = (controls[stage][dst] - contribution(src, stage)) % mod
                            stats["subtractions"] += 1
                else:
                    values = inverse[controls[j][u]]
                    choices = {x // 2: x % 2 for x in values}
                    assert sorted(choices) == sorted(tag for tag, _ in row)
                    for tag, incoming in row:
                        take = choices[tag]
                        edges[j][u][tag] = (incoming, take)
                        if j < levels:
                            shift = levels - j - 1
                            dest = (u & ~(1 << shift)) | (take << shift)
                            arrivals[j + 1][dest].append((tag, (u >> shift) & 1))

        # Traverse just the recorded adjacent switches, without using target addresses.
        returned = {i: data[targets[i]] for i in removed}
        reversed_data = [0] * size
        for i in removed:
            reversed_data[targets[i]] += gradients[i]
        for i in active:
            if i in removed:
                continue
            stats["successful"] += 1
            addr, tag = permutation[i], labels[i]
            for stage in range(levels):
                assert (stage, addr, tag) not in flagged
                _, take = edges[stage][addr][tag]
                shift = levels - 1 - stage
                addr = (addr & ~(1 << shift)) | (take << shift)
            assert addr == targets[i]
            reversed_data[addr] += gradients[i]
        for u, final in enumerate(edges[-1]):
            for tag in final:
                addr = u
                for j in range(levels, 0, -1):
                    pred, _ = edges[j][addr][tag]
                    shift = levels - j
                    addr = (addr & ~(1 << shift)) | (pred << shift)
                index = perm_inv[addr]
                assert index not in returned
                returned[index] = data[u]
        assert returned == {i: data[targets[i]] for i in active}
        assert reversed_data == [sum(gradients[i] for i in active if targets[i] == u)
                                 for u in range(size)]
        stats["removed"] += len(removed)
    assert min(stats[k] for k in ("overfull", "collision", "successful", "wrapped", "subtractions")) > 0
    return dict(stats)


def record_checks():
    # Brute-force the record recursion with partial prime powers in its first prefix.
    stats = Counter()
    for limit in (64, 101, 173):
        n, window = 3 * limit ** 2 + 11, 3 * limit
        cutoff, cap, max_length = 13, 5, 18
        rows = {}
        dense = {j: (1597 * j + 211) % 1009 for j in range(1, limit + 1)}
        for z in range(limit, 0, -1):
            a = (limit // z).bit_length() - 1
            L = 1 << (a + 1)
            parent_start = (n - window) // z - (z % 9)
            min_prime = factors(z)[0][0] if z > 1 else limit + cutoff + 1
            for q in range((n - window) // z + 1, n // z + 1):
                s = smooth(q, cutoff)
                if omega(s) > cap or len(ordered_divisors(factors(s))) > max_length:
                    continue
                ps = factors(s)
                star = 1
                for p in (p for p, e in ps for _ in range(e)):
                    if star * p > L:
                        break
                    star *= p
                stats["shared_prime"] += int(any(z % p == 0 for p, _ in factors(star)))
                stats["partial"] += int(any(0 < dict(factors(star)).get(p, 0) < e for p, e in ps))
                basic = [dense.get(z * d, 0) for d in ordered_divisors(factors(star))]
                values = [[dense[z]]]
                prefix = 1
                for i, (p, e) in enumerate(ps, 1):
                    if p >= min_prime:
                        break
                    prefix *= p ** e
                    exact = [dense.get(z * d, 0) for d in ordered_divisors(factors(prefix))]
                    if prefix <= L:
                        item = basic[:len(exact)]
                    else:
                        item = values[i - 1][:]
                        for j in range(1, e + 1):
                            d = p ** j
                            if z * d > limit:
                                item.extend([0] * len(values[i - 1]))
                            else:
                                stats["positive_child"] += 1
                                assert d <= L and q % d == 0
                                assert (limit // (z * d)).bit_length() - 1 < a
                                assert smooth(q // d, cutoff) == s // d
                                assert q // d == (parent_start + d - 1) // d + (q - parent_start) // d
                                item.extend(rows[z * d, q // d][i - 1])
                    assert item == exact, (z, q, s, i)
                    values.append(item)
                rows[z, q] = values
                stats["records"] += 1
    assert min(stats[k] for k in ("partial", "positive_child", "shared_prime")) > 0
    return dict(stats)


def entropy_checks():
    """Rational checks for the endpoint count and clipping allowances of S3--S4."""
    checked = 0
    for logH, step in product((19, 48, 95, 150), (Fraction(1, 100), Fraction(1, 32))):
        for s in (Fraction(3, 5), Fraction(7, 10), Fraction(4, 5), Fraction(9, 10)):
            top = (s + 2 * step) * logH
            rmax = -(-top.numerator // top.denominator) + 2
            for rx in range(int((s + step) * logH) + 2):
                ratio = min(Fraction(1), Fraction(rx, 1) / (s * logH))
                bound = int((s * min(ratio, 1 - ratio) + 6 * step) * logH) + 8
                cap = 2 * sum(comb(rmax, i) for i in range(min(rmax, bound) + 1))
                if 2 * bound <= rmax:
                    # Exact integer version of the cumulative binomial entropy upper bound.
                    assert (cap // 2 * bound ** bound * (rmax - bound) ** (rmax - bound)
                            <= rmax ** rmax)
                for length in range(rx, rmax + 1):
                    max_choice = min(length, rx + int(3 * step * logH) + 1)
                    assert min(max_choice, length - rx) <= bound
                    for chosen in range(rx, max_choice + 1):
                        assert min(chosen, length - chosen) <= bound
                        checked += 1
                    total = sum(comb(length, i) for i in range(length + 1)
                                if min(i, length - i) <= bound)
                    assert total <= cap
    # A high-end vector of a shorter prefix may disappear from the end of the longer one.
    assert omega(6) == 2 and omega(210 // 6) == 2 and omega(6 // 6) == 0
    return checked


def critical_numbers():
    """Exact rational enclosures, including the residual sign at the two endpoints."""
    precision = 10 ** 30

    def lower(x):
        return Fraction(x * precision // 1, precision)

    def upper(x):
        return -lower(-x)

    def log_bounds(x):
        assert 1 <= x <= 2
        z = (x - 1) / (x + 1)
        # atanh series and the remaining geometric progression
        limit = 30
        value = 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(limit))
        tail = 2 * z ** (2 * limit + 1) / ((2 * limit + 1) * (1 - z * z))
        return lower(value), upper(value + tail)

    def exp_negative(x):
        assert 0 < x < 1
        high = sum((-x) ** k / factorial(k) for k in range(31))
        low = high - x ** 31 / factorial(31)
        return lower(low), upper(high)

    l2, u2 = log_bounds(Fraction(2))
    l3over2, u3over2 = log_bounds(Fraction(3, 2))

    def residual(d):
        lo = exp_negative(u2 / (1 + d))[0]
        hi = exp_negative(l2 / (1 + d))[1]
        return (1 - d - (1 + d) * log_bounds(1 + hi)[1],
                1 - d - (1 + d) * log_bounds(1 + lo)[0])

    d1, d2 = Fraction(360122750379, 10 ** 12), Fraction(360122750380, 10 ** 12)
    assert residual(d1)[0] > 0 and residual(d2)[1] < 0
    low, high = 1 / (1 + u2), 1 / (1 + l2)
    estimates = {
        "gamma_star": (low, high),
        "gamma_1": (low * (1 + (1 - u3over2) * low), high * (1 + (1 - l3over2) * high)),
        "d_star": (d1, d2),
        "gamma_2": ((1 + d1) * low, (1 + d2) * high)
    }
    digits = 10 ** 11
    return {name: (str(lo * digits // 1), str(-((-hi * digits) // 1)))
            for name, (lo, hi) in estimates.items()}


def main():
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    print("CRT events (all, positive)", event_checks())
    print("Mobius high terms, split matrices", overlay_checks())
    print("assignments, initial/final conditional means", expectation_checks())
    print("joint conditional means", joint_conditioning())
    print("routing", check_network(Random(20261226)))
    print("prefix records", record_checks())
    print("endpoint choices", entropy_checks())
    print("critical interval endpoints scaled by 10^11", critical_numbers())
    print("PASS")


if __name__ == "__main__":
    main()
