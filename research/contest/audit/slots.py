"""Unbounded-integer oracle for R6.2. Temporary data stays inside this folder."""
import os
import argparse
from pathlib import Path
import random
import struct
import subprocess
from tempfile import TemporaryDirectory

P=998244353
HERE=Path(__file__).resolve().parent


def encode(values,beta,w,count):
    # Pairwise concatenation limits the bit-volume of the Python temporaries.
    shift=beta
    while len(values)>1:
        values=[a+(b<<shift) for a,b in zip(values[::2],values[1::2])]
        shift*=2
    value=values[0]
    if value.bit_length()>w*count:
        raise ArithmeticError("fixture overflow")
    if w==32:
        return value.to_bytes(4*count,"little")
    mask=(1<<w)-1
    digits=[]
    for i in range(count):
        digits.append(value&mask)
        value>>=w
    return struct.pack("<"+"I"*count,*digits)


def generate(path):
    rng=random.Random(20261226)
    layouts=[]
    for L in range(1,41):
        for q in (1,3):
            ell=max(1,(L-1).bit_length())
            E=min(11,L+1,12*ell)
            for i in sorted({0,1,min(E,3),min(E,5),E if L==40 else 0}):
                layouts.append((L,q,ell,E,i))
    with path.open("wb") as f:
        f.write(struct.pack("<I",len(layouts)))
        for L,q,ell,E,i in layouts:
            C=P**q
            depth=3*E+3+(2*E+28)//29
            beta=30*q*depth+2
            w=max(8,4*L//5)
            size=2**i
            count=(size*beta+w-1)//w
            cap=1<<(max(1,L//(q*ell)).bit_length()-1)
            block=min(size,cap)
            f.write(struct.pack("<7I",L,q,i,w,depth,beta,count))
            bound=C**(depth-i)
            def emit(v):
                if max(v)>=1<<beta or min(v)<0:
                    raise ArithmeticError("invalid slot width")
                f.write(encode(v,beta,w,count))
            a=[(bound-1,1,0,rng.randrange(bound))[j%4] for j in range(size)]
            b=[(bound-1,0,bound-1,rng.randrange(bound))[j%4] for j in range(size)]
            emit([1]*size)
            emit(a)
            emit(b)
            emit([(x+y)%bound for x,y in zip(a,b)])
            emit([bound+y-x for x,y in zip(a,b)])
            emit([x*C for x in a] if i else a)
            maximum=C**(i+1)*(size//block)-1
            left=[maximum if j%3==0 else rng.randrange(maximum+1) for j in range(size)]
            right=[maximum if j%5==0 else rng.randrange(maximum+1) for j in range(size)]
            product=[]
            for j in range(0,size,block):
                for k in range(block):
                    product.append(sum(left[j+t]*right[j+k-t] for t in range(k+1))*C**(E-i))
            if max(product)>=bound:
                raise ArithmeticError("proof bound violated")
            emit(left)
            emit(right)
            emit(product)
            scalar=C**(depth-E)-1 if not i else rng.randrange(C**(depth-E))
            f.write(encode([scalar*C**E],beta,w,(beta+w-1)//w))
            f.write((scalar%C).to_bytes(12,"little"))


def main():
    parser=argparse.ArgumentParser()
    available=[v for v in ("r6p1","r6p2") if (HERE.parent/"release"/v/"AstraHybrid.cpp").is_file()]
    parser.add_argument("--release",choices=available,default="r6p2")
    release=parser.parse_args().release
    with TemporaryDirectory(dir=HERE) as tmp:
        test=Path(tmp)/"fixture.bin"
        exe=Path(tmp)/"check.exe"
        generate(test)
        flags=["-std=c++23","-O2","-mavx2","-mbmi2","-mlzcnt","-D_GLIBCXX_ASSERTIONS","-ftrapv"]
        if release=="r6p1":
            flags.append("-DCHECK_R6P1")
        if os.name=="nt":
            flags.append("-static")
        subprocess.run(["g++",*flags,str(HERE/"check_slots.cpp"),"-o",str(exe)],check=True)
        subprocess.run([str(exe),str(test)],check=True)


if __name__=="__main__":
    main()
