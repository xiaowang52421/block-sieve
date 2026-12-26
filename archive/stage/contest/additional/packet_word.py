"""Lookup-free divisor packets for the O_b(m sqrt(L) log L) word algorithm.

The proof is in packets.md.  This implements the exact transformations on
lists of integers, using fixed multipliers of the asymptotic word length.
It is a verifier and research prototype, not a wall-time claim for Python.
"""
from collections import Counter, defaultdict
from math import isqrt, prod

from word_exact import direct_rows, exact_product, folded, lowlog, sieve_range


def factor_lists(m):
    """Ascending prime factors with their complete exponents."""
    fac = [[] for _ in range(m+1)]
    primes = []
    for p in range(2,m+1):
        if fac[p]:
            continue
        primes.append(p)
        for x in range(p,m+1,p):
            e, a = 1, x//p
            while a%p == 0:
                e += 1
                a //= p
            fac[x].append((p,e))
    return fac,primes


def prime_labels(n,S,m,l,fac):
    L=n.bit_length()
    extra=(8*L-1).bit_length()
    h=S.bit_length()-1+extra
    bits=L+h+4
    z=lowlog(n,h,bits)
    val=[0]*(m+1)
    for x in range(2,m+1):
        p=fac[x][0][0]
        val[x]=lowlog(x,h,bits) if p==x else val[p]+val[x//p]
    bias=(1<<extra)-1+2*L
    return ([0]+[(a+bias)>>extra for a in val[1:]],
            [0]+[(a-z+bias)>>extra for a in val[1:l+1]])


def indices(fac):
    values, degrees=[1],[0]
    for p,e in fac:
        num=len(values)
        v=1
        for j in range(1,e+1):
            v*=p
            for i in range(num):
                values.append(v*values[i])
                degrees.append(degrees[i]+j)
    return values,degrees


def exterior(n,F,G,b,fac,powers):
    """Squarefree zeta, with b-adic degree filtering in all three directions."""
    m=isqrt(n)
    l=n//(m+1)
    end=m+l+1
    f=[0]+[(F[i]-F[i-1])%b for i in range(1,m+1)]
    g=[0]+[(G[i]-G[i-1])%b for i in range(1,m+1)]
    ans=[0]*end
    M=m.bit_length()
    for s in range(1,m+1):
        if any(e==1 for _,e in fac[s]):
            continue
        lim=m//s
        all_r=[]
        edges=defaultdict(list)
        for r in range(1,lim+1):
            if all(e==1 and s%p!=0 for p,e in fac[r]):
                all_r.append(r)
                for p,_ in fac[r]:
                    edges[p].append((r//p,r))
        paths=[edge for group in edges.values() for edge in group]
        deg=[len(fac[i]) for i in range(lim+1)]
        wf=[0]*(lim+1)
        wg=[0]*(lim+1)
        for r in all_r:
            if s*r<=l:
                q=end-s*r
                wf[r]=((G[q]-G[m])%b)*powers[M-deg[r]]
                wg[r]=((F[q]-F[m])%b)*powers[M-deg[r]]
        for u,v in paths:
            wf[u]-=wf[v]
            wg[u]-=wg[v]
        for a in indices(fac[s])[0]:
            c=s//a
            x,y=[0]*(lim+1),[0]*(lim+1)
            for r in all_r:
                x[r]=f[a*r]*powers[deg[r]]
                y[r]=g[c*r]*powers[deg[r]]
            for u,v in paths:
                x[v]+=x[u]
                y[v]+=y[u]
            z=[x[i]*y[i] for i in range(lim+1)]
            tx=[x[i]*wf[i] for i in range(lim+1)]
            ty=[y[i]*wg[i] for i in range(lim+1)]
            for u,v in reversed(paths):
                z[v]-=z[u]
                tx[u]+=tx[v]
                ty[u]+=ty[v]
            for r in all_r:
                q=powers[M-deg[r]]
                if z[r]%powers[deg[r]] or tx[r]%q or ty[r]%q:
                    raise ArithmeticError("zeta divisibility failure")
                ans[s*r]+=z[r]//powers[deg[r]]
                if c*r<=l:
                    ans[end-c*r]+=tx[r]//q
                if a*r<=l:
                    ans[end-a*r]+=ty[r]//q
    for i in range(1,m+1):
        ans[i]=(ans[i-1]+ans[i])%b
    return f,g,ans


class Packets:
    """Sparse interleaved integer vectors indexed by a small-prime prefix."""
    def __init__(self, fac, f, g, A, C, cap, max_tau, max_deg, bit_budget, stats):
        self.fac=fac
        self.m=len(f)-1
        self.l=len(C)-1
        self.cap=cap
        self.stats=stats
        self.powers=[1]
        for _ in range(3*max_deg+3):
            self.powers.append(self.powers[-1]*cap)
        self.bits=B=(128*max_tau*self.powers[-1]).bit_length()
        self.step=W=48*B
        self.slot=(1<<B)-1
        self.recip=((1<<(2*B))-1)//cap+1
        self.limit=K=min(max_tau,max(1,bit_budget//W))
        self.keep=(1<<(K*W))-1
        self.ones=self.keep//((1<<W)-1)
        self.mask=self.ones*self.slot
        self.line=((1<<W)-1)//self.slot
        self.zero=(0,)*6
        self.rows=[[] for _ in f]
        self.out=[[] for _ in f]
        self.masks=[]
        for rt in range(16):
            masks=[0,0,0]
            for z in range(47):
                r=(rt+2*(z&15)+(z>>4))&15
                if 1<=r<=4:
                    masks[0]|=self.slot<<(B*z)
                if rt&1 and r==0:
                    masks[1]|=self.slot<<(B*z)
                if z>=32 and r==(-(rt&1)&15):
                    masks[2]|=self.slot<<(B*z)
            self.masks.append(masks)
        for d in range(1,self.m+1):
            tag=((A[d]//2)&7)+16*(A[d]&1)
            mask=self.masks[C[d]&15] if d<=self.l else (0,0,0)
            self.rows[d].append((f[d]<<(B*tag),g[d]<<(B*tag),*mask,0))
            self.out[d].append([0,0,0])
            count=1
            degree=0
            for i,(p,e) in enumerate(fac[d]):
                if count*(e+1)>K or degree+e>max_deg:
                    break
                ptr=d
                children=[]
                for j in range(e+1):
                    children.append((e-j,self.rows[ptr][i]))
                    ptr//=p
                self.rows[d].append(self.combine(children,count,e))
                self.out[d].append([0,0,0])
                count*=e+1
                degree+=e
        stats["prefix_tables"]+=1
        stats["max_capacity"]=max(stats["max_capacity"],K)

    def combine(self, children, count, e):
        span=count*self.step
        ones=self.ones&((1<<span)-1)
        rec=[0]*6
        for a,t in children:
            rec[0]|=(t[0]*self.powers[a])<<(a*span)
            rec[1]|=(t[1]*self.powers[a])<<(a*span)
            for i in range(2,5):
                rec[i]|=t[i]<<((e-a)*span)
            rec[5]|=(t[5]+a*ones)<<((e-a)*span)
        return tuple(rec)

    def reduce(self, value):
        q=((value*self.recip)>>(2*self.bits))&self.mask
        return value-q*self.cap

    def add(self,d,i,slot,value):
        a=self.out[d][i]
        a[slot]=self.reduce(a[slot]+value)

    def descend(self):
        for d in range(self.m,0,-1):
            count=1
            for _,e in self.fac[d][:len(self.out[d])-1]:
                count*=e+1
            for i in range(len(self.out[d])-1,0,-1):
                p,e=self.fac[d][i-1]
                count//=e+1
                span=count*self.step
                mask=(1<<span)-1
                ptr=d
                for j in range(e+1):
                    for slot in range(3):
                        self.add(ptr,i-1,slot,(self.out[d][i][slot]>>(j*span))&mask)
                    ptr//=p
        return [[0]+[self.out[d][0][s] for d in range(1,self.l+1)] for s in range(3)]

    def path(self, fac):
        primes=[1]
        lengths=[1]
        for p,e in fac:
            if lengths[-1]*(e+1)>self.limit:
                break
            primes.append(primes[-1]*p**e)
            lengths.append(lengths[-1]*(e+1))
        h=len(lengths)-1

        def read(u,i):
            if u>self.m:
                return self.zero
            if u*primes[i]<=self.m:
                return self.rows[u*primes[i]][i]
            p,e=fac[i-1]
            self.stats["split"]+=1
            children=[]
            for a in range(e+1):
                if u>self.m:
                    break
                children.append((a,read(u,i-1)))
                u*=p
            return self.combine(children,lengths[i-1],e)

        def write(u,i,slot,value):
            if u>self.m:
                return
            if u*primes[i]<=self.m:
                self.add(u*primes[i],i,slot,value)
                return
            p,e=fac[i-1]
            span=lengths[i-1]*self.step
            mask=(1<<span)-1
            for a in range(e+1):
                if u>self.m:
                    break
                write(u,i-1,slot,(value>>((e-a)*span))&mask)
                u*=p
        return h,lengths[h],read,write

    def process(self,fac,final):
        h,D,read,write=self.path(fac)
        all_u,deg=indices(fac[h:])
        high=len(all_u)
        self.stats["high_words"]+=high
        self.stats["packed_v"]+=1
        self.stats["max_low"]=max(self.stats["max_low"],D)
        self.stats["max_high"]=max(self.stats["max_high"],high)
        self.stats["divisors"]+=D*high
        data=[read(u,h) for u in all_u]
        left=[row[0]*self.powers[e] for row,e in zip(data,deg)]
        right=[row[1]*self.powers[e] for row,e in zip(data,deg)]
        if high<=16:
            co=[0]*(2*high-1)
            for i,f in enumerate(left):
                for j,g in enumerate(right):
                    co[i+j]+=f*g
        else:
            self.stats["packet_fft"]+=1
            co=exact_product(left,right)
        total=sum(e for _,e in fac)
        mask=(1<<(D*self.step))-1
        carry=0
        for i in range(high):
            slot=co[i]+carry
            word=slot&mask
            carry=slot>>(D*self.step)
            j=high-1-i
            row=data[j]
            for kind in ((0,) if final else (1,2)):
                t=word&row[2+kind]
                t=((t*self.line)>>(47*self.bits))&self.mask
                t*=self.powers[deg[j]]
                for bit in range(total.bit_length()):
                    mark=((row[5]>>bit)&self.ones)*self.slot
                    t=(t&~mark)|(t&mark)*self.powers[1<<bit]
                denom=self.powers[total]
                if t%denom:
                    raise ArithmeticError("carry-suppression divisibility failure")
                write(all_u[j],h,kind,self.reduce(t//denom))


def packet_chunk(factors,fac,f,g,A,C,cap,budget,final,stats,L):
    ell=max(1,(L-1).bit_length())
    max_tau,max_degree=1,0
    good,bad=[],[]
    for _,vfac in factors:
        D=prod(e+1 for _,e in vfac)
        E=sum(e for _,e in vfac)
        if D>L**12 or E>128*ell:
            bad.append(vfac)
        else:
            max_tau=max(max_tau,D)
            max_degree=max(max_degree,E)
            good.append(vfac)
    vec=Packets(fac,f,g,A,C,cap,max_tau,max_degree,budget,stats)
    for vfac in good:
        vec.process(vfac,final)
    for vfac in bad:
        for t,z,both,term in direct_rows(vfac,A,f,g,cap,stats):
            if t>=len(C):
                continue
            lane=kind_of(C[t],z,both,final)
            if lane is not None:
                vec.add(t,0,lane,term)
    return vec.descend()


def kind_of(ct,z,both,final):
    total=(ct+z)&15
    if final:
        return 0 if 1<=total<=4 else None
    if ct&1 and total==0:
        return 1
    if both and total==(-(ct&1)&15):
        return 2
    return None


def packet_solve(n,F,G,b=998244353,*,budget_factor=1024,stats=None):
    if budget_factor<1:
        raise ValueError("invalid packet width")
    def resolution(m,L,ell):
        return m*ell//isqrt(L)
    def batches(lo,hi,primes,fac,f,g,A,C,cap,final,stats,L):
        m=len(f)-1
        budget=budget_factor*b.bit_length()*L
        for first in range(lo,hi+1,m):
            last=min(hi,first+m-1)
            factors=sieve_range(first,last,primes,m)
            stats["near_chunks"]+=1
            yield packet_chunk(factors,fac,f,g,A,C,cap,budget,final,stats,L)
    return solve_layers(n,F,G,b,stats,resolution,batches)


def solve_layers(n,F,G,b,stats,resolution,batches):
    if n<1 or b<2:
        raise ValueError("invalid arguments")
    m=isqrt(n)
    l=n//(m+1)
    end=m+l+1
    if len(F)!=end or len(G)!=end or F[0] or G[0]:
        raise ValueError("invalid prefix table length or index zero")
    if any(not 0<=x<b for row in (F,G) for x in row):
        raise ValueError("prefix values must be in [0,b)")
    if stats is None:
        stats=Counter()
    L=n.bit_length()
    ell=max(1,(L-1).bit_length())
    raw=max(16,resolution(m,L,ell))
    S=1<<(raw-1).bit_length()
    J=min((L-1).bit_length(),S.bit_length()-4)
    fac,primes=factor_lists(m)
    fullA,fullC=prime_labels(n,S,m,l,fac)
    powers=[1]
    for _ in range(L+8):
        powers.append(powers[-1]*b)
    f,g,ans=exterior(n,F,G,b,fac,powers)
    for j in range(J,-1,-1):
        s=S>>j
        A=[(a+(1<<j)-1)>>j for a in fullA]
        C=[(c+(1<<j)-1)>>j for c in fullC]
        if j==J:
            u=[0]*(max(A)+1)
            v=[0]*len(u)
            for i in range(1,m+1):
                u[A[i]]+=f[i]
                v[A[i]]+=g[i]
            z=exact_product(u,v)
            for i in range(1,len(z)):
                z[i]+=z[i-1]
            for t in range(1,l+1):
                if C[t]<=0:
                    ans[end-t]+=z[min(-C[t],len(z)-1)]
        else:
            P=4*(j+1)*s
            values,heights=[],[]
            for odd in (0,1):
                D=folded(A,f,g,P,powers,b,odd)
                pp=P>>odd
                raw,w=[0]*(l+1),[-1]*(l+1)
                for t in range(1,l+1):
                    if not odd and not C[t]&1:
                        continue
                    target=(-C[t]-(C[t]&1)-2)//2 if odd else -C[t]
                    if target>=0:
                        w[t],r=divmod(target,pp)
                        raw[t]=D[r]
                values.append(raw)
                heights.append(w)
        K=max(map(max,heights)) if j<J else -1
        for k in range(max(0,K),-1,-1):
            if k==0 and j:
                continue
            shift=4*k*(j+1)
            lo=n*(s-4)//(s<<shift)+1
            hi=n>>shift
            cap=powers[k+1]
            if hi<lo:
                continue
            if k>10*ell or hi**5<n**4:
                stats["far_chunks"]+=(hi-lo+m)//m
                for _,vfac in sieve_range(lo,hi,primes,m):
                    for t,code,both,term in direct_rows(vfac,A,f,g,cap,stats):
                        if t>l:
                            continue
                        kind=kind_of(C[t],code,both,k==0)
                        if kind==0:
                            ans[end-t]+=term
                        elif kind is not None:
                            h=heights[kind-1][t]
                            if h<k:
                                raise ArithmeticError("inconsistent low digit")
                            values[kind-1][t]-=term*powers[h-k]
            else:
                for rows in batches(lo,hi,primes,fac,f,g,A,C,cap,k==0,stats,L):
                    for t in range(1,l+1):
                        if k==0:
                            ans[end-t]+=rows[0][t]
                        else:
                            for kind in range(2):
                                term=rows[kind+1][t]
                                if term:
                                    h=heights[kind][t]
                                    if h<k:
                                        raise ArithmeticError("inconsistent packet height")
                                    values[kind][t]-=term*powers[h-k]
                                    stats["alias_outputs"]+=1
        if j<J:
            for raw,w in zip(values,heights):
                for t in range(1,l+1):
                    if w[t]>=0:
                        q,r=divmod(raw[t],powers[w[t]])
                        if r or q<0:
                            raise ArithmeticError("inconsistent folded digit")
                        ans[end-t]+=q
    return [x%b for x in ans]
