"""Section 45: exact slice ranks and single-output multiplication counts."""
from math import isqrt
from folded import endpoints
from verify import rank_mod


def d(n):
    m = isqrt(n)
    return 2*m - int(n < m*(m+1))


def total(n):
    m = isqrt(n)
    return sum(d(q) for q in range(1,m+1)) + sum(d(n//t) for t in range(1,n//(m+1)+1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(1,401):
        Q = endpoints(n)
        assert len(Q) == d(n)
        assert total(n) == sum(len(endpoints(q)) for q in Q)
        for q in Q:
            # These are nested prefix vectors; distinct nonzero rows are independent.
            ends = {q//x for x in Q if x <= q}
            assert ends.issubset(Q) and len(ends) == d(q)
            if n <= 75:
                mat = [[int(x*y <= q) for x in Q] for y in Q]
                assert all(rank_mod(mat,p) == d(q) for p in (2,101))
        for B in (1,2,3,5,7,11):
            anchors = sum(d(n//Q[min(i+B,len(Q))-1]) for i in range(0,len(Q),B))
            assert B*anchors <= total(n)+B*d(n)
    print("n,table_length,one_output_rank_sum,normalized")
    for m in (10,100,1000,10000,100000,1000000):
        n = m*m
        value = total(n)
        print(n,d(n),value,f"{value/n**0.75:.9f}",sep=",")

