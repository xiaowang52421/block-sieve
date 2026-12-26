"""Shared weighted zeta transforms for the fixed-modulus word problem.

On the word RAM one table operates on two short words. The production
resolution makes the word budget too short for two slots at ordinary n.
The tests also exercise the actual table at smaller slot widths. No Python
timing is used as a complexity claim.
"""
from math import isqrt, prod
from packet_word import kind_of, solve_layers
from word_exact import direct_rows, sieve_range


class PackedArithmetic:
    """Slotwise addition, subtraction and multiplication, including real tabulation."""

    def __init__(self, modulus, budget):
        self.modulus=modulus
        self.bits=(modulus-1).bit_length()
        self.lanes=1<<(max(1,budget//self.bits).bit_length()-1)
        self.width=self.bits*self.lanes
        self.broadcast=((1<<self.width)-1)//((1<<self.bits)-1)
        if self.lanes==1:
            self.add=lambda x,y:(x+y)%modulus
            self.sub=lambda x,y:(x-y)%modulus
            self.mul=lambda x,y:(x*y)%modulus
        else:
            bit_mask=(1<<self.bits)-1
            size=1<<self.width
            table=[]
            for y in range(size):
                for x in range(size):
                    a=s=p=0
                    for j in range(0,self.width,self.bits):
                        u=(x>>j)&bit_mask
                        v=(y>>j)&bit_mask
                        a|=((u+v)%modulus)<<j
                        s|=((u-v)%modulus)<<j
                        p|=((u*v)%modulus)<<j
                    table.append((a,s,p))
            self.add=lambda x,y:table[x|(y<<self.width)][0]
            self.sub=lambda x,y:table[x|(y<<self.width)][1]
            self.mul=lambda x,y:table[x|(y<<self.width)][2]

    def join(self,left,right,half):
        if half>=self.lanes:
            return left+right
        return [left[0] | (right[0]<<(self.bits*half))]

    def split(self,vec,half):
        if half>=self.lanes:
            h=half//self.lanes
            return vec[:h],vec[h:]
        shift=self.bits*half
        return [vec[0]&((1<<shift)-1)],[vec[0]>>shift]


def assignments(factors):
    """All ordered factorizations of the powerful part, no duplicate prime copies."""
    def expand(i,a,b,c):
        if i==len(factors):
            yield a,b,c
            return
        p,e=factors[i]
        x=p**e
        aa=a
        for j in range(e+1):
            bb,cc=b,c*x
            for _ in range(e-j+1):
                yield from expand(i+1,aa,bb,cc)
                bb*=p
                cc//=p
            aa*=p
            x//=p
    yield from expand(0,1,1,1)


class ZetaInterval:
    def __init__(self,fac,f,g,A,C,cap,final,L,T,budget,stats):
        self.fac=fac
        self.f,self.g=f,g
        self.m=len(f)-1
        self.l=len(C)-1
        self.A,self.C=A,C
        self.cap=cap
        self.final=final
        self.stats=stats
        self.T=T
        self.bound=L**120
        self.lift=[1]
        for _ in range(T+1):
            self.lift.append(self.lift[-1]*cap)
        self.op=PackedArithmetic(self.lift[-1],budget)
        self.factor=cap*self.op.broadcast
        self.tables=[None]*(1+min(self.m,self.bound))
        self.answer=[[0]*(self.l+1) for _ in range(3)]
        stats["max_lanes"]=max(stats["max_lanes"],self.op.lanes)
        stats["table_intervals"]+=int(self.op.lanes>1)

    def join(self,lo,hi,half):
        """Linear zeta butterfly (X,Y) -> (X,X+cap*Y)."""
        op=self.op
        blank=[0]*((half+op.lanes-1)//op.lanes)
        out={}
        for color in lo.keys()|hi.keys():
            x,y=lo.get(color,blank),hi.get(color,blank)
            z=[op.add(a,op.mul(b,self.factor)) for a,b in zip(x,y)]
            out[color]=op.join(x,z,half)
        return out

    def split(self,weights,half):
        """Signed transpose (X,Y) -> (Y-X,cap*Y)."""
        op=self.op
        low,high={},{}
        for color,vec in weights.items():
            x,y=op.split(vec,half)
            low[color]=[op.sub(b,a) for a,b in zip(x,y)]
            high[color]=[op.mul(b,self.factor) for b in y]
        return low,high

    def merge(self,dst,src):
        op=self.op
        for color,v in src.items():
            if color in dst:
                dst[color]=[op.add(x,y) for x,y in zip(dst[color],v)]
            else:
                dst[color]=v

    def product(self,left,right,r):
        op=self.op
        out={}
        for tag,x in left.items():
            for code,y in right.items():
                color=(tag+code)&15
                if not self.final and not color&1 and not tag&1:
                    continue
                z=[op.mul(a,b) for a,b in zip(x,y)]
                self.merge(out,{color:z})
        scale=self.lift[self.T-r]*op.broadcast
        return {k:[op.mul(a,scale) for a in w] for k,w in out.items()}

    def base(self,stride):
        if self.tables[stride] is None:
            self.stats["strides"]+=1
            tab=[[] for _ in range(self.m//stride+1)]
            for d in range(1,len(tab)):
                if any(e!=1 for p,e in self.fac[d]):
                    continue
                i=stride*d
                z=self.A[i]&15
                tab[d].append(({z:[self.f[i]]},{z:[self.g[i]]},{}))
                for j,(p,_) in enumerate(self.fac[d][:self.T]):
                    x,y=tab[d//p][j],tab[d][j]
                    tab[d].append((self.join(x[0],y[0],1<<j),
                                   self.join(x[1],y[1],1<<j),{}))
            self.tables[stride]=tab
        return self.tables[stride]

    def process(self,factors):
        strong=[(p,e) for p,e in factors if e>1]
        primes=[p for p,e in factors if e==1]
        s=prod(p**e for p,e in strong)
        r=len(primes)
        if s>self.bound or r>self.T:
            for t,z,both,value in direct_rows(factors,self.A,self.f,self.g,self.cap,self.stats):
                if t<=self.l:
                    lane=kind_of(self.C[t],z,both,self.final)
                    if lane is not None:
                        self.answer[lane][t]=(self.answer[lane][t]+value)%self.cap
            return
        prefix=[1]
        for p in primes:
            prefix.append(prefix[-1]*p)

        def read(tab,which,u,i):
            if u>=len(tab):
                return {}
            d=u*prefix[i]
            if d<len(tab):
                return tab[d][i][which]
            self.stats["cross_inputs"]+=1
            self.stats["weighted_cross"]+=1<<i
            lo=read(tab,which,u,i-1)
            hi=read(tab,which,u*primes[i-1],i-1)
            return self.join(lo,hi,1<<(i-1))

        def send(tab,u,i,weights):
            if u>=len(tab):
                return
            d=u*prefix[i]
            if d<len(tab):
                self.merge(tab[d][i][2],weights)
            else:
                self.stats["cross_outputs"]+=1
                self.stats["weighted_cross"]+=1<<i
                lo,hi=self.split(weights,1<<(i-1))
                send(tab,u,i-1,lo)
                send(tab,u*primes[i-1],i-1,hi)

        self.stats["normal_products"]+=1
        self.stats["max_rank"]=max(self.stats["max_rank"],r)
        for a,b,c in assignments(strong):
            if a<=self.m and b<=self.m and c<=self.l:
                self.stats["strong_assignments"]+=1
                self.stats["root_slots"]+=1<<r
                left=read(self.base(a),0,1,r)
                right=read(self.base(b),1,1,r)
                send(self.base(c),1,r,self.product(left,right,r))

    def recover(self):
        for stride,tab in enumerate(self.tables):
            if tab is None:
                continue
            for d in range(len(tab)-1,0,-1):
                levels=tab[d]
                if not levels:
                    continue
                for j in range(len(levels)-1,0,-1):
                    p=self.fac[d][j-1][0]
                    lo,hi=self.split(levels[j][2],1<<(j-1))
                    self.merge(tab[d//p][j-1][2],lo)
                    self.merge(levels[j-1][2],hi)
                t=stride*d
                if t>self.l:
                    continue
                for color,word in levels[0][2].items():
                    value,rem=divmod(word[0],self.lift[self.T])
                    if rem or value>=self.cap:
                        raise ArithmeticError("shared denominator failed")
                    lane=kind_of(self.C[t],color,not color&1,self.final)
                    if lane is not None:
                        self.answer[lane][t]=(self.answer[lane][t]+value)%self.cap
        return self.answer


def zeta_solve(n,F,G,b=998244353,*,stats=None):
    def resolution(m,L,ell):
        return isqrt(m*m*ell//L)
    def batches(lo,hi,primes,fac,f,g,A,C,cap,final,stats,L):
        ell=max(1,(L-1).bit_length())
        interval=ZetaInterval(fac,f,g,A,C,cap,final,L,12*ell,L//24,stats)
        stats["near_intervals"]+=1
        for _,vfac in sieve_range(lo,hi,primes,len(f)-1):
            interval.process(vfac)
        yield interval.recover()
    return solve_layers(n,F,G,b,stats,resolution,batches)
