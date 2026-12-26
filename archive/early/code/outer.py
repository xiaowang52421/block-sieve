"""Independent finite checks of W14--W23. Python 3.10+, standard library.

We use small tunable cutoffs to exercise all branches. This test materializes
the scalar entries of the short records and uses direct ring arithmetic inside
a channel. The rank-layer transform and its two adjoints are separately
checked in prime_rows.py. Timing this file does not test the word-time bound.
"""
from collections import Counter
from math import isqrt
from random import Random

from folded import sieve, divisors


def merge_sorted(a, b, width):
    """Merge sorted lists using one retained block. Last blocks can be short."""
    if not a or not b:
        return a+b
    out = []
    carry = sorted(a[:width]+b[:width])
    out.extend(carry[:width])
    carry = carry[width:]
    i, j = min(width, len(a)), min(width, len(b))
    while i < len(a) or j < len(b):
        if j == len(b) or i < len(a) and a[i] <= b[j]:
            nxt = a[i:i+width]
            i += len(nxt)
        else:
            nxt = b[j:j+width]
            j += len(nxt)
        mixed = sorted(carry+nxt)
        # With a short final block, keep the largest width items.
        out.extend(mixed[:-width])
        carry = mixed[-width:]
    return out+carry


def order(keys, width):
    groups = [sorted(keys[i:i+width]) for i in range(0, len(keys), width)]
    if not groups:
        return []
    while len(groups) > 1:
        B = []
        for i in range(0,len(groups)-1,2):
            B.append(merge_sorted(groups[i],groups[i+1],width))
        if len(groups)%2:
            B.append(groups[-1])
        groups = B
    return groups[0]


def routed_rows(values, steps, width, tile):
    """Carry relative addresses through both sorts for the repeated loads."""
    n = len(values)-1
    rows = {p: [0] for p in steps}
    copies = [0]*(n+1)
    for lo in range(1, n+1, tile):
        end = min(n+1,lo+tile)
        keys = [(j-lo, 0, 0, 0) for j in range(lo,end)]
        for p in steps:
            for k in range((lo+p-1)//p, (end-1)//p+1):
                keys.append((k*p-lo,1,p,k))
                copies[k*p] += 1
        gathered = []
        back = Counter()
        loc = -1
        for address,is_request,p,k in order(keys,width):
            if not is_request:
                loc = address
            else:
                assert loc == address
                gathered.append((p,k,values[lo+loc]))
                back[lo+loc] += 1
        for p,k,value in order(gathered,width):
            assert k == len(rows[p])
            rows[p].append(value)
        assert all(back[j] == copies[j] for j in range(lo,end))
    for p,row in rows.items():
        assert row[1:] == values[p::p]
    return rows


def quotient_table(n, m, M, tile, unit, margin, counts):
    """Approximate the quotient using the tangent, then handle flagged indices."""
    out = [0]*(M+1)
    for q0 in range(m+1,M+1,tile):
        slope = unit*n//(q0*q0)
        intercept = unit*n//q0
        for j in range(min(tile, M-q0+1)):
            q = q0+j
            a = intercept-slope*j
            assert abs(a*q-n*unit) <= margin*q
            whole, frac = divmod(a,unit)
            if min(frac,unit-frac) <= 2*margin:
                out[q] = n//q
                counts["flagged"] += 1
            else:
                out[q] = whole
                counts["unflagged"] += 1
            assert out[q] == n//q
    return out


def outer_maps(n, K, z, D, mod, f, g, h, counts):
    """Return the product prefix map and adjoints, checking each against enumeration."""
    m = isqrt(n)
    A = (m+K-1)//K
    M = n//(A+1)
    Z, P = 1 << z, 1 << K
    assert 1 < D < Z < P and K < Z and M//Z <= m and M//D <= m
    assert len(f) == len(g) == len(h) == m+1
    fac = sieve(M)  # also used by the independent audit
    primes = [k for k in range(2,m+1) if fac[k] == [(k,1)]]
    def least(x):
        return fac[x][0][0] if x > 1 else M+P+1

    qtab = quotient_table(n, m, M, 3, 1 << 20, (1 << 20)*5//m+5, counts)
    h_prefix = [0]*(m+1)
    for i in range(A+1,m+1):
        h_prefix[i] = (h_prefix[i-1]+h[i])%mod
    weight = [h_prefix[m] if q <= m else h_prefix[qtab[q]] for q in range(M+1)]
    H = [0]*(M+1)
    df, dg = [0]*(m+1), [0]*(m+1)
    seen = set()

    def term(q,x,y,w):
        assert x*y == q and w == weight[q]
        if x <= m and y <= m:
            H[q] = (H[q]+f[x]*g[y])%mod
            df[x] = (df[x]+w*g[y])%mod
            dg[y] = (dg[y]+w*f[x])%mod

    def mark(q,kind):
        assert 1 <= q <= M and q not in seen
        seen.add(q)
        counts[kind] += 1

    # Small products and the branch where the prefix reaches D.
    for q in range(1,m+1):
        mark(q,"ordinary")
        for x in divisors(fac[q]):
            term(q,x,q//x,weight[q])
    for d in range(D,min(M,D*Z)+1):
        p = fac[d][-1][0]
        if p > Z or d//p >= D:
            continue
        for v in range(m//d+1,M//d+1):
            if least(v) < p:
                continue
            q = d*v
            mark(q,"short_prefix")
            if v%p == 0:
                counts["shared_prime"] += 1
            for a in divisors(fac[d]):
                c = d//a
                for i in divisors(fac[v]):
                    if c%p == 0 and i%p == 0:
                        counts["rejected_duplicate"] += 1
                        continue
                    term(q,a*i,c*(v//i),weight[q])

    def payload(v):
        base = 1 << (v.bit_length()-1)
        return [weight[d*v] if m < d*v <= M else 0 for d in range(1,min(D,M//base+1))]

    def d_legal(v):
        return range(m//v+1,min(D,M//v+1))

    active = {v for v in range(m//D+1,M+1) if least(v)>Z}
    for p in primes:
        if p <= Z:
            continue
        for u in range(1,M//(p*p)+1):
            v = u*p*p
            if v <= m//D or least(u) < p:
                continue
            active.remove(v)
            for d in d_legal(v):
                q = d*v
                mark(q,"square_exception")
                for x in divisors(fac[q]):
                    term(q,x,q//x,weight[q])

    def consume(p,u,weights,kind):
        assert least(u)>p>Z
        v = p*u
        assert weights == payload(v)
        for d in d_legal(v):
            q = d*v
            mark(q,kind)
            for a in divisors(fac[d]):
                c = d//a
                for i in divisors(fac[u]):
                    j = u//i
                    if kind == "large_prime":
                        assert least(i)>p and least(j)>p
                    term(q,a*p*i,c*j,weights[d-1])
                    term(q,a*i,c*p*j,weights[d-1])

    # The routing masks are recomputed from the remaining sources and p < P^-(u).
    t = z
    while t < K:
        ps = [p for p in primes if 1 << t < p <= (1 << min(2*t,K))]
        for inp in (f,g):
            routed_rows(inp,ps,5,113)
        for start in range(m//D+1,M+1,137):
            end = min(M+1,start+137)
            records = []
            for v in range(start,end):
                if v in active:
                    w = payload(v)
                    for part in range(0,len(w),t):
                        records.append((v-start,part,0,0,0,w[part:part+t]))
            for p in ps:
                for u in range((start+p-1)//p,(end-1)//p+1):
                    if p >= least(u):
                        continue
                    count = min(D-1,M//(1 << ((p*u).bit_length()-1)))
                    for part in range(0,count,t):
                        records.append((p*u-start,part,1,p,u,[]))
            sent = []
            source = None
            for addr,part,kind,p,u,short in order(records,7):
                if not kind:
                    source = (addr,part,short)
                else:
                    assert source[:2] == (addr,part)
                    sent.append((p,u,part,source[2]))
            queues = {}
            for p,u,part,short in order(sent,7):
                dst = queues.setdefault((p,u),[])
                assert len(dst) == part
                dst.extend(short)
            for (p,u),row in queues.items():
                active.remove(p*u)
                consume(p,u,row,"medium_prime")
        t *= 2

    # Reverse indexing from u to the unique least prime dividing a rough row.
    for u in range(1,M//P+1):
        for p in primes:
            if p*u > M or p >= least(u):
                break
            v = p*u
            if p <= P or v <= m//D:
                continue
            active.remove(v)
            consume(p,u,payload(v),"large_prime")
    assert all(least(v)>m for v in active)
    for q in range(1,M+1):
        if q not in seen:
            assert fac[q][-1][0]>m
            counts["unreachable"] += 1

    # Transpose the gather r(q) = prefix[floor(n/q)] and compare every direction.
    dh = [0]*(m+1)
    for q in range(1,M+1):
        j = m if q <= m else qtab[q]
        dh[j] = (dh[j]+H[q])%mod
    for x in range(m-1,A,-1):
        dh[x] = (dh[x]+dh[x+1])%mod

    F,G,B = [0]*(m+1),[0]*(m+1),[0]*(M+1)
    for i in range(1,m+1):
        for j in range(1,min(m,M//i)+1):
            q = i*j
            w = h_prefix[min(m,n//q)]
            B[q] = (B[q]+f[i]*g[j])%mod
            F[i] = (F[i]+w*g[j])%mod
            G[j] = (G[j]+w*f[i])%mod
    assert (H,df,dg) == (B,F,G)
    for q in range(1,M+1):
        B[q] = (B[q]+B[q-1])%mod
    assert dh[A+1:] == [B[n//x] for x in range(A+1,m+1)]
    assert sum(df[i]*f[i] for i in range(m+1))%mod == sum(dh[i]*h[i] for i in range(m+1))%mod
    return df, dg, [0]*(A+1)+dh[A+1:]


def check_outer(n, K, z, D, mod, rng, counts):
    m = isqrt(n)
    f,g,h = ([0]+[rng.randrange(mod) for _ in range(m)] for _ in range(3))
    outer_maps(n,K,z,D,mod,f,g,h,counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(250878)
    for width in range(1,13):
        for attempt in range(500):
            vals = [rng.randrange(37) for _ in range(rng.randrange(1,250))]
            assert order(vals,width) == sorted(vals)
    counts = Counter()
    sizes = [64,79,100,140,199,211,255,256,300,321,416,512,625,829,1024,1201,1536,2048,2560,4096]
    total = 0
    for i,m in enumerate(sizes):
        for j,mod in enumerate([2,6,17,998244353]):
            z,K,D = [(3,4,5),(4,7,9),(4,9,11),(3,6,7)][(i+j)%4]
            n = m*m+[0,m,2*m,rng.randrange(2*m+1)][j]
            check_outer(n,K,z,D,mod,rng,counts)
            total += 1
    assert min(counts[k] for k in ("ordinary","short_prefix","medium_prime","large_prime","shared_prime",
                                   "square_exception","rejected_duplicate","flagged","unflagged","unreachable"))>0
    print("PASS",total,"cutoff and transposed tests, largest n",max(sizes)**2+2*max(sizes))
    print("PASS 6000 merge tests")
    for name in sorted(counts):
        print(name,counts[name])

