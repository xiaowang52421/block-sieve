"""W27-W28: three actual calls to the unlabelled window, mod 998244353.
The coarse term and endpoint fixes use independent direct enumeration here."""
from math import isqrt
from random import Random
from collections import Counter
from labels import FixedLog
from reduce_to_window import reference_window

p = 998244353
z = 911660635
assert z*z % p == p-1


def solve(n,W,f,g,call,stats):
    m = isqrt(n)
    A = len(f)-1
    U = 1 << ((m.bit_length()-1).bit_length())
    logs = FixedLog(n)
    Q = logs.unit
    # ln(2) approximated from above to within 1/n.
    num = 2*n*(logs.ln2+Q//(2*n))
    S = U*((num+Q*U*W-1)//(Q*U*W))
    assert S >= 6 and W >= 7
    def label(x,y):
        value = S*(logs.binary(x)-logs.binary(y))
        result = (value+Q//n+Q-1)//Q
        assert (y**S << max(0,result)) >= (x**S << max(0,-result))
        return result
    a = [0]+[label(x,1) for x in range(1,A+1)]
    c = [0]+[label(t,n) for t in range(1,A+1)]
    H = [0]*(A+1)
    for k in (0,1,3):
        weight = (pow(z,-k,p)+pow(z,-2*k,p))*pow(4,-1,p)%p
        F = [v*pow(z,k*i,p)%p for v,i in zip(f,a)]
        G = [v*pow(z,k*i,p)%p for v,i in zip(g,a)]
        Qk = call(n,W,F,G,p)
        stats["calls"] += 1
        for t in range(1,A+1):
            H[t] += weight*pow(z,k*c[t],p)*Qk[t]
    cutoff = n-W+(8*U*W*W+n-1)//n
    for t in range(1,A+1):
        target = 0
        for x in range(1,A+1):
            for y in range(1,A+1):
                v = x*y*t
                b = a[x]+a[y]+c[t]
                product = f[x]*g[y]
                if v<=n:
                    target += product
                if b<=0:
                    H[t] += product
                if n-W<v<=n:
                    if v==n or v<=cutoff:
                        fix = int(b>0)-int(b%4 in (1,2))
                        H[t] += fix*product
                        stats["plus"] += int(fix>0)
                        stats["minus"] += int(fix<0)
                    else:
                        assert -1 <= b <= 2
                        stats["inside"] += 1
                else:
                    assert (v<=n) == (b<=0)
        H[t] %= p
        assert H[t] == target%p
        stats["outputs"] += 1
    return H


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use enabled assertions")
    stats = Counter()
    rng = Random(1410)
    for n in (64,125,216,512,729,1000,1728,4096,8192,10000,15360,19683,30000,32768,65536,100000,117649):
        m = isqrt(n)
        A = min(80,m)
        for W in (7, max(8,m//2),m,2*m):
            f,g = ([0]+[rng.randrange(p) for _ in range(A)] for _ in range(2))
            solve(n,W,f,g,reference_window,stats)
            stats["examples"] += 1
    assert stats["calls"] == 3*stats["examples"] and stats["inside"]>0
    print("PASS",dict(stats))
