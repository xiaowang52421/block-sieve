"""Optional NumPy checks for Sections 47-52. Not a proof of the asymptotic bounds."""
from math import isqrt, log, pi, sin, sqrt
import numpy as np

from folded import endpoints


def differences(n):
    D = endpoints(n)
    x = np.array(D,dtype=np.int64)
    step = np.eye(len(D))-np.eye(len(D),k=-1)
    scores = []
    for t in D:
        q = n//t
        M = (np.multiply.outer(x,x) <= q).astype(float)
        prefix = step.T @ M @ step
        vals = np.linalg.svd(prefix,compute_uv=False)
        h = len(endpoints(q))
        want = 1/sin(pi/(4*h+2))-1
        assert abs(sum(vals)-want) < 3e-10
        assert np.count_nonzero(vals>1e-8) == h
        scores.append(want)
    return np.linalg.norm(scores)


def full_grid(n):
    D = endpoints(n)
    x = np.array(D,dtype=np.int64)
    s = 8*n
    # Ceil(s ln x) via high-precision Decimal, with the exact label of 1.
    from decimal import Decimal, localcontext, ROUND_CEILING
    with localcontext() as ctx:
        ctx.prec = 70
        a = np.array([int((s*Decimal(j).ln()).to_integral_value(rounding=ROUND_CEILING))
                      for j in D],dtype=np.int64)
        B = int(s*Decimal(n).ln())+3
    N = 4*(B+1)
    weights = np.zeros(N)
    weights[:B+1] = np.exp(np.arange(B+1)/(2*s))
    c = np.fft.fft(weights)/N
    v = np.exp((-1/(2*s)+2j*pi*np.arange(N)[:,None]/N)*a[None,:])
    got = np.einsum('li,lj,lk,l->ijk',v,v,v,c,optimize=True)
    want = (x[:,None,None]*x[None,:,None]*x[None,None,:] <= n).astype(float)
    err = np.max(np.abs(got-want))
    assert err < 1e-9
    return err


def window_gram(n, A, W):
    # Check the row overlaps via a prefix of the multiplicative table.
    vals = np.arange(1,A+1,dtype=np.int64)
    q = np.multiply.outer(vals,vals).reshape(-1)
    counts = np.bincount(q,minlength=A*A+1).cumsum()
    lo = np.minimum((n-W)//vals,A*A)
    hi = np.minimum(n//vals,A*A)
    gram = np.maximum(0,counts[np.minimum.outer(hi,hi)]-counts[np.maximum.outer(lo,lo)])
    if A <= 110:
        full = ((n-W < vals[:,None]*q[None,:]) & (vals[:,None]*q[None,:] <= n)).astype(float)
        assert np.array_equal(full @ full.T,gram)
    e = np.linalg.eigvalsh(gram)
    assert e.min()>-1e-7
    return np.sqrt(np.maximum(e,0)).sum()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    for n in [*range(1,90),100,255,360,512,1024,4096]:
        s = differences(n)
    print(f"PASS prefix slices for 95 sizes, n=4096 combined lower={s:.8f}")
    err = max(full_grid(n) for n in [2,3,4,5,7,8,15,16,25,31,32,48,64])
    print(f"PASS exact-grid Fourier identity for 13 sizes, max numeric deviation {err:.3g}")
    print("n,A,W,window_flattening_trace_norm")
    for m in (64,100,144,225,256,400,625,900,1024,1600):
        n = m*m
        K = isqrt(m.bit_length())
        A = (m+K-1)//K
        W = min(n//2,round(m*log(n)))
        print(n,A,W,f"{window_gram(n,A,W):.8f}",sep=",")

