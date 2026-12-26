"""Seven-slice lemma A. Verify the integer certificates by rectangular systems.
Run with Python >=3.10 and assertions enabled. No external libraries."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from bisect import bisect_left

TESTS = (
    ("513156","704135","304136", ((0,-1,0),(1,-1,0),(0,1,2))),
    ("714137","517153","614056", ((-1,0,1),(-1,0,1),(-1,0,1))),
)
def vec(j):
    return tuple((j>>i)&1 for i in (2,1,0))
E=[vec(4),vec(2),vec(1)]
Z=vec(0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mul(t,a):return tuple(t*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(x,y):return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
def det(a,b,c):return dot(a,cross(b,c))
def line(t,h,a):
    return add(vec(t),mul(a,vec(h))), add(vec(t),mul(a-1,vec(h)))

def solve(cols,b):
    M=[list(map(Q,row)) for row in zip(*cols,b)]
    n=len(cols)
    for j in range(n):
        i=next(i for i in range(j,len(M)) if M[i][j])
        M[i],M[j]=M[j],M[i]
        M[j]=[a/M[j][j] for a in M[j]]
        for i,row in enumerate(M):
            if i!=j:
                M[i]=[x-row[j]*y for x,y in zip(row,M[j])]
    assert all(not any(row) for row in M[n:])
    u=[row[-1] for row in M[:n]]
    assert all(x.denominator==1 for x in u)
    return list(map(int,u))

def image(code,kind,free):
    # kind 0/1/2 denotes I/II/III. The first two types of chain 2 are free.
    a,b,c,d,p,u=map(int,code)
    P={};U={}
    P[-1],U[-1]=line(1,a,b)
    s=int(kind==2)
    if free:
        assert not s
        P[1],U[1]=vec(c),vec(d)
    else:
        P[s],U[s]=line(0,c,d)
    if free or s:P[0],U[0]=vec(p),vec(u)
    v={i:sub(P[i],U[i]) for i in P}
    w={i:sub(P[i],U[i+1]) for i in P if i+1 in P}
    assert all(abs(det(v[i],w[i],v[i+1]))==1 for i in w)
    if not free:assert cross(v[s],P[s])==Z
    def equations(X0,X1,z):
        # v[-1] annihilates the unknown v[-1] x X[-1]. Other rows are full.
        rhs={i:mul((i==s)-(kind!=1 and i==-1),cross(P[i],z))
             for i in range(-1,s+1)}
        val=[dot(v[-1],add(rhs[-1],cross(w[-1],X0)))]
        val.extend(sub(sub(cross(v[0],X0),cross(w[0],X1) if 0 in w else Z),rhs[0]))
        if s:val.extend(sub(cross(v[1],X1),rhs[1]))
        return val
    cols=[equations(e,Z,Z) for e in E]
    if s:cols.extend(equations(Z,e,Z) for e in E)
    if free:cols.append(equations(Z,v[1],Z))
    out=[]
    for e in E:
        X=solve(cols,mul(-1,equations(Z,Z,e)))
        out.append(cross(sub(vec(2),U[0]),X[:3]))
    return out

def certificates():
    seen=set()
    for a,b,c,ref in TESTS:
        T=[]
        for i,j in product(range(3),repeat=2):
            X=image(a if i!=2 else b,i,i!=2)
            Y=image(c,j,False)
            val=det(*(sub(x,y) for x,y in zip(X,Y)))
            assert val==ref[i][j],(a,i,j,val)
            if abs(val)==1:seen.add((i,j))
            T.append(val)
        print("det(R2-R3)",T)
    assert len(seen)==9
    print("Verified all nine pairs with determinants +1 or -1.")

def data(n):
    m=isqrt(n)
    return list(range(1,m+1))+[n//j for j in range(n//(m+1),0,-1)]

def check_positions(n):
    m=isqrt(n);q=isqrt(n//6)
    D=data(n)
    idx={x:i for i,x in enumerate(D)}
    D2={t:data(n//t) for t in (2,3)}
    C={(a,k):0 for a in (2,3) for k in (1,2,3)}
    count=0
    prev={}
    for k in range(5,q-5):
        if abs(3*k-m)<=20:continue
        y=n//(6*k)
        for a in (2,3):
            c=6//a;V=D2[c]
            B=n//(a*k)
            r=idx[n//B]
            s=idx[n//(c*y)]
            p=bisect_left(V,D[s])
            assert V[p]==D[s] and p>0
            sm=idx[V[p-1]]
            assert r<=s<=r+1
            assert sm<r
            assert s==r or sm==r-1
            assert s<idx[n//(n//(a*(k+1)))]
            shape=3 if s>r else 1 if sm==r-1 else 2
            if a==3 or shape==3:
                if a in prev:assert s-prev[a]>=2
                prev[a]=s
            if a==2 and shape!=3:assert idx[n//(n//(a*(k+1)))]>=s+2
            C[a,shape]+=1
            count+=1
    return count,C

if __name__=='__main__':
    certificates()
    counts={(a,k):0 for a in (2,3) for k in (1,2,3)}
    samples=[j*j+h for j in [300,511,777,1024,1701,3000,5100,12345,40000,100000]
             for h in (0,j-1,j,2*j)]
    for n in samples:
        cnt,positions=check_positions(n)
        for key in counts:counts[key]+=positions[key]
    assert all(counts.values())
    print(len(samples),"values of n,",sum(counts.values()),"local positions,",counts)

