"""Reference for the O(sqrt(n) log n) fixed-modulus word-RAM construction.

Integer-only. No table of all short strings, no external FFT, no sparse oracle.
Each integer touched by the implementation has O_b(log n) bits.  Python wall
time is not the word-RAM estimate.  For contest submissions see the C++ code.
"""

from collections import Counter
from math import isqrt, prod


def rounded_product(u, v, bits):
    a, b = u
    c, d = v
    return (a*c - b*d) >> bits, (a*d + b*c) >> bits


def roots_of_unity(N, bits):
    """table[m//2+j] approximates exp(2*pi*i*j/m), times 2**bits."""
    Q = 1 << bits
    table = [(0, 0)]*N
    cx, sy = -Q, 0
    m = 2
    while m <= N:
        if m == 4:
            cx, sy = 0, Q
        elif m > 4:
            cx = isqrt(((Q+cx)*Q) // 2)
            sy = (sy*Q) // (2*cx)
        w = (Q, 0)
        for j in range(m//2):
            table[m//2+j] = w
            w = rounded_product(w, (cx, sy), bits)
        m *= 2
    return table


def transform(x, table, bits, inverse):
    N = len(x)
    j = 0
    for i in range(1, N):
        b = N//2
        while j & b:
            j ^= b
            b >>= 1
        j ^= b
        if i < j:
            x[i], x[j] = x[j], x[i]
    h = 1
    while h < N:
        for j in range(h):
            cx, sy = table[h+j]
            w = (cx, -sy if inverse else sy)
            for i in range(j, N, 2*h):
                a, b = x[i]
                c, d = rounded_product(x[i+h], w, bits)
                x[i], x[i+h] = (a+c, b+d), (a-c, b-d)
        h *= 2


def exact_product(a, b):
    """Ordinary nonnegative polynomial product by a proved-precision FFT."""
    want = len(a) + len(b) - 1
    logN = max(2, (want - 1).bit_length())
    N = 1 << logN
    bits = 80 + 20*logN + 8*max(max(a), max(b), 2).bit_length()
    roots = roots_of_unity(N, bits)
    x = [(v << bits, 0) for v in a] + [(0, 0)]*(N-len(a))
    y = [(v << bits, 0) for v in b] + [(0, 0)]*(N-len(b))
    transform(x, roots, bits, False)
    transform(y, roots, bits, False)
    for i in range(N):
        x[i] = rounded_product(x[i], y[i], bits)
    transform(x, roots, bits, True)
    den = N << bits
    out = []
    for r, s in x:
        w = (r+den//2)//den
        if w < 0 or 4*abs(r-w*den) >= den or 4*abs(s) >= den:
            raise ArithmeticError("FFT did not meet the rounding bound")
        out.append(w)
    if any(out[want:]):
        raise ArithmeticError("nonzero padding")
    return out[:want]


def lowlog(x, h, bits):
    """Returns an integer l with 0 <= 2**h * log2(x) - l < 2."""
    e = x.bit_length()-1
    u = x << (bits-e)
    y = e
    for _ in range(h):
        u = (u*u) >> bits
        b = int(u >= 2 << bits)
        u >>= b
        y = 2*y+b
    return y


def labels(n, S, m, l):
    h = S.bit_length()+2
    bits = n.bit_length()+h+4
    z = lowlog(n, h, bits)
    u = [0]+[lowlog(i, h, bits) for i in range(1, m+1)]
    return ([0]+[(x+9)//8 for x in u[1:]],
            [0]+[(x-z+9)//8 for x in u[1:l+1]])


def small_primes(m):
    keep = bytearray([1])*(m+1)
    primes = []
    for i in range(2, m+1):
        if keep[i]:
            primes.append(i)
            for j in range(i*i, m+1, i):
                keep[j] = 0
    return primes


def sieve_range(lo, hi, primes, chunk):
    for first in range(lo, hi+1, chunk):
        rem = list(range(first, min(hi+1, first+chunk)))
        fac = [[] for _ in rem]
        for p in primes:
            if p*p > hi:
                break
            for i in range((-first) % p, len(rem), p):
                e = 0
                while rem[i] % p == 0:
                    rem[i] //= p
                    e += 1
                fac[i].append((p, e))
        for i, r in enumerate(rem):
            if r > 1:
                fac[i].append((r, 1))
            yield first+i, fac[i]


def divisor_indices(fac):
    """Mixed-radix ordering and sum of carry prefixes without divisibility tests."""
    divs = [1]
    color = [0]
    step = 0
    r = len(fac)+1
    for p, e in fac:
        length = len(divs)
        power = 1
        for j in range(1, e+1):
            power *= p
            for i in range(length):
                divs.append(divs[i]*power)
                color.append((color[i]+j*step) % r)
        step = ((e+1)*step+1) % r
    return divs, color


def raw_karatsuba(x, y):
    """A polynomial product on radix-2**bits limbs; defer normalization."""
    n = len(x)
    if n <= 8:
        out = [0]*(2*n)
        for i, v in enumerate(x):
            if v:
                for j, w in enumerate(y):
                    out[i+j] += v*w
        return out
    h = n//2
    low = raw_karatsuba(x[:h], y[:h])
    high = raw_karatsuba(x[h:], y[h:])
    mix = raw_karatsuba([x[i]+x[i+h] for i in range(h)],
                        [y[i]+y[i+h] for i in range(h)])
    out = low + high
    for i in range(n):
        out[h+i] += mix[i]-low[i]-high[i]
    return out


def limb_product(x, y, bits):
    out = raw_karatsuba(x, y)
    mask = (1 << bits)-1
    carry = 0
    for i, v in enumerate(out):
        u = v+carry
        out[i], carry = u & mask, u >> bits
    if carry:
        raise ArithmeticError("radix product overflow")
    return out


def packed_rows(fac, A, f, g, cap, word, stats):
    """Yield (t, residue, both_odd, value) for x*y*t=v, modulo cap.

    Sufficient space for all carry colors and 48 low label positions.
    Each slot fits into one limb apart from an alignment crossing.
    """
    divs, col = divisor_indices(fac)
    D = len(divs)
    r = len(fac)+1
    slot = (D*cap*cap).bit_length()
    if slot > word:
        raise ArithmeticError("limb too short")
    raw_len = 96*r*D*slot
    size = 1 << ((raw_len+word-1)//word).bit_length()
    stats['largest_limbs'] = max(stats['largest_limbs'],size)
    stats['packed_v'] += 1
    stats['packed_divisors'] += D
    left, right = [0]*size, [0]*size
    mask = (1 << word)-1
    for i, d in enumerate(divs):
        if d >= len(f):
            continue
        z = ((A[d]//2)&7) + 16*(A[d]&1)
        pos = (48*(2*r*i+col[i])+z)*slot
        j, s = divmod(pos, word)
        for vec, v in ((left, f[d]), (right, g[d])):
            vec[j] |= (v << s) & mask
            vec[j+1] |= v >> (word-s)
    out = limb_product(left, right, word)
    keep = (1 << slot)-1
    for i, t in enumerate(reversed(divs)):
        if t >= len(f):
            continue
        for z in range(47):
            tot = 0
            for color in (col[i], col[i]+r):
                pos = (48*(2*r*i+color)+z)*slot
                j, s = divmod(pos, word)
                tot += ((out[j] >> s) | (out[j+1] << (word-s))) & keep
            if tot:
                yield t, (2*(z&15)+(z>>4))&15, z>=32, tot % cap


def direct_rows(fac, A, f, g, cap, stats):
    """For v with few triples relative to D, straight enumeration is cheaper."""
    stats['direct_v'] += 1
    def dfs(i, x, y, t):
        if max(x, y, t) >= len(f):
            return
        if i == len(fac):
            stats['direct_rows'] += 1
            yield t, (A[x]+A[y])&15, bool(A[x]&A[y]&1), (f[x]*g[y]) % cap
            return
        p, e = fac[i]
        pxt = p**e
        xx = x
        for j in range(e+1):
            yy, tt = y, t*pxt
            for _ in range(e-j+1):
                yield from dfs(i+1,xx,yy,tt)
                yy *= p
                tt //= p
            xx *= p
            pxt //= p
    yield from dfs(0,1,1,1)


def outer(n, F, G, b):
    m = isqrt(n)
    l = n//(m+1)
    end = m+l+1
    f = [0]+[(F[i]-F[i-1]) % b for i in range(1,m+1)]
    g = [0]+[(G[i]-G[i-1]) % b for i in range(1,m+1)]
    ans = [0]*end
    for i in range(1,m+1):
        for j in range(1,m//i+1):
            ans[i*j] += f[i]*g[j]
    for i in range(1,m+1):
        ans[i] = (ans[i]+ans[i-1])%b
    for t in range(1,l+1):
        for i in range(1,l//t+1):
            q = end-t*i
            ans[end-t] += f[i]*(G[q]-G[m])+g[i]*(F[q]-F[m])
    return f,g,ans


def folded(A, f, g, period, powers, b, odd):
    P = period >> odd
    u, v = [0]*P, [0]*P
    for i in range(1,len(f)):
        if odd and not A[i]&1:
            continue
        height, k = divmod(A[i] >> odd, P)
        u[k] += f[i]*powers[height]
        v[k] += g[i]*powers[height]
    prod_xy = exact_product(u,v)
    for i in range(P-1):
        prod_xy[i] += b*prod_xy[i+P]
    return prod_xy[:P]


def solve(n, F, G, b=998244353, *, stats=None, direct_ratio=16, block_scale=1):
    """Use ascending quotient order, index 0 reserved. Exact for any b>=2.

    direct_ratio controls only the constant in the local algorithm selection.
    block_scale=1 is the normal packing width. All digit products use the
    explicit recursive multiplier above, including when direct_ratio=0.
    """
    if n<1 or b<2 or direct_ratio<0 or block_scale<1:
        raise ValueError("invalid n, modulus, or packing option")
    m = isqrt(n)
    l = n//(m+1)
    end = m+l+1
    if len(F)!=end or len(G)!=end or F[0] or G[0]:
        raise ValueError("prefix tables must have d+1 entries with index 0 zero")
    if any(not 0<=x<b for row in (F,G) for x in row):
        raise ValueError("prefix values must be in [0,b)")
    if stats is None:
        stats = Counter()
    L = n.bit_length()
    S = 1 << max(4,(m-1).bit_length())
    J = min((L-1).bit_length(),S.bit_length()-4)
    fullA, fullC = labels(n,S,m,l)
    primes = small_primes(m)
    powers = [1]
    for _ in range(L+6):
        powers.append(powers[-1]*b)
    word = 8*(L+2)*b.bit_length()*block_scale
    chunk = max(1,m//L)
    f,g,ans = outer(n,F,G,b)
    for j in range(J,-1,-1):
        s = S >> j
        A = [(a+(1<<j)-1)>>j for a in fullA]
        C = [(c+(1<<j)-1)>>j for c in fullC]
        if j==J:
            u = [0]*(max(A)+1)
            v = [0]*len(u)
            for i in range(1,m+1):
                u[A[i]] += f[i]
                v[A[i]] += g[i]
            z = exact_product(u,v)
            stats['fft_products'] += 1
            for i in range(1,len(z)):
                z[i] += z[i-1]
            for t in range(1,l+1):
                if C[t]<=0:
                    ans[end-t] += z[min(-C[t],len(z)-1)]
        else:
            P = 4*(j+1)*s
            values, heights = [], []
            for odd in (0,1):
                D = folded(A,f,g,P,powers,b,odd)
                stats['fft_products'] += 1
                pp = P >> odd
                raw, w = [0]*(l+1), [-1]*(l+1)
                for t in range(1,l+1):
                    if not odd and not (C[t]&1):
                        continue
                    target = (-C[t]-(C[t]&1)-2)//2 if odd else -C[t]
                    if target>=0:
                        w[t], rem = divmod(target,pp)
                        raw[t] = D[rem]
                values.append(raw)
                heights.append(w)
        K = max(map(max,heights)) if j<J else -1
        for k in range(max(0,K),-1,-1):
            if k==0 and j:
                continue
            shift = 4*k*(j+1)
            lo = n*(s-4)//(s<<shift)+1
            hi = n >> shift
            cap = powers[k+1]
            for _,fac in sieve_range(lo,hi,primes,chunk):
                D = prod(e+1 for _,e in fac)
                D3 = prod((e+1)*(e+2)//2 for _,e in fac)
                if D3 <= direct_ratio*D:
                    rows = direct_rows(fac,A,f,g,cap,stats)
                else:
                    rows = packed_rows(fac,A,f,g,cap,word,stats)
                for t, ra, both, term in rows:
                    if t>l:
                        continue
                    z = (ra+C[t]+k*(4*(j+1)*s))&15
                    if k==0:
                        if 1<=z<=4:
                            ans[end-t] += term
                            stats['final_terms'] += 1
                    else:
                        if C[t]&1 and z==0:
                            odd = 0
                        elif both and z==(-(C[t]&1)&15):
                            odd = 1
                        else:
                            continue
                        w = heights[odd][t]
                        if w<k:
                            raise ArithmeticError("inconsistent folded degree")
                        values[odd][t] -= term*powers[w-k]
                        stats['alias_terms'] += 1
                        stats['odd_alias_terms' if odd else 'all_alias_terms'] += 1
                        stats['highest_alias'] = max(stats['highest_alias'],k)
        if j<J:
            for raw,w in zip(values,heights):
                for t in range(1,l+1):
                    if w[t]>=0:
                        q,r = divmod(raw[t],powers[w[t]])
                        if r or q<0:
                            raise ArithmeticError("folded digit did not divide exactly")
                        ans[end-t] += q
    return [x%b for x in ans]
