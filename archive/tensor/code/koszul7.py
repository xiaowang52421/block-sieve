"""Seven-slice direct exterior map. All matrix coefficients are finite-field elements.
The field arithmetic helper comes from wedge.py in the previous research package."""
from itertools import combinations
from math import isqrt
from random import Random
from verify_lifts import data
from wedge import Scalars

def matrix(n):
    D=data(n)
    r=0
    while (r+1)**3<=n:r+=1
    I=D[r:-r]
    m=len(I)
    pos={x:j for j,x in enumerate(I)}
    sums=[]
    for t in (1,2,3):
        a=[{} for _ in I]
        V=data(n//t)
        for l,x in enumerate(V):
            if x not in pos:continue
            j=pos[x]
            for i,b in ( (len(V)-1-l,1), (len(V)-2-l,-1)):
                if i>=0 and V[i] in pos:a[j][pos[V[i]]]=b
        # Check directly via finite differences, no rank formula used here.
        for j,y in enumerate(I):
            for i,x in enumerate(I):
                val=sum((-1)**(e+f)*(D[i+r+e]*D[j+r+f]*t<=n)
                        for e in (0,1) for f in (0,1))
                assert a[j].get(i,0)==val
        sums.append(a)
    return m,r,sums

def ext(A,n,F,rng):
    V=[[rng.randrange(F.size) for _ in range(3)] for _ in range(n)]
    T= [[{i:1} for i in range(n)]]+[[{i:V[i][a]} for i in range(n)] for a in range(3)]
    T+= [[{x:F.signed(v) for x,v in col.items()} for col in M] for M in A]
    def update(C,k,v,sign):
        if sign%2:v=F.sub(0,v)
        C[k]=F.sub(C.get(k,0),F.sub(0,v))

    def all_columns():
        # Direct Lambda^3 -> Lambda^4 map on one mixed half.
        src=list(combinations(range(7),3))
        dst=list(combinations(range(7),4))
        for J in src:
            routes=[]
            for i in range(7):
                if i not in J:
                    dest=tuple(sorted((*J,i)))
                    routes.append((i,dst.index(dest)*n,dest.index(i)))
            for j in range(n):
                col={}
                for i,start,parity in routes:
                    for k,z in T[i][j].items():update(col,start+k,z,parity)
                yield col

    def diff(t,i,j,a):
        return F.mul[T[t+4][j][i]][F.sub(V[i][a],V[j][a])]

    def first():
        for t in range(3):
            for j in range(n):
                yield {3*i+a:diff(t,i,j,a) for i in T[t+4][j] for a in range(3)}

    def middle():
        for j in range(n):
            for b in range(3):
                for k in range(3):
                    c={}
                    for a in range(3):
                        if a==b:continue
                        t=3-a-b
                        for i in T[t+4][j]:
                            for h in range(3):
                                if h==k:continue
                                z=3-h-k
                                update(c,(3*i+a)*3+h,diff(t,i,j,z),
                                       int((a+1)%3!=b)+int((h+1)%3!=z))
                    yield c
    s=F.rank(first())
    t=F.rank(middle())
    full=F.rank(all_columns())
    assert full>=20*n+2*s+t,(n,s,t,full)
    return s,t,full

if __name__=='__main__':
    rng=Random(1703)
    fields=[Scalars(2),Scalars(257)]
    print("n,char,d,N,first,middle,mixed_exterior,additions_by_minor")
    for z in [49,63,64,65,77,100,109,124,125,126,143,144,169,197,
              225,243,256,299,324,400,511,512,513,624,625,729,900,1024,1296,1600]:
        N,r,A=matrix(z)
        for F in fields:
            a,b,k=ext(A,N,F,rng)
            print(z,F.char,N+2*r,N,a,b,k,(k+9)//10,sep=',',flush=True)

