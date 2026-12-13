"""Exact degree-two checker. Standard Python only; no solver or symmetry quotient."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from fractions import Fraction
import sys

def require(ok):
    if not ok: raise ValueError("invalid certificate")

def verify(n):
    require(5 <= n <= 35 and n%2 == 1)
    k=n//2
    p=n-2
    rows=Path(__file__).with_name(f'C{n}.txt').read_text().splitlines()
    poly=defaultdict(int)
    strict=False
    for offset in range(n):
        for sign in (-1,1):
            def edge(a,b):
                return tuple(sorted(((offset+sign*a)%n,(offset+sign*b)%n)))
            def read(token):
                kind=token[0]
                args=[int(c,36) for c in token[1:]]
                require(all(a<n for a in args) and len(set(args))==len(args))
                if kind=='C':
                    i,=args
                    u=[1]*n
                    u[i]=u[(i+k)%n]=k
                    require(sum(u)==2*p+1)
                    return {edge(a,b):p*int(b-a in (k,k+1))-u[a]*u[b]
                            for a,b in combinations(range(n),2)}
                require(kind=='T')
                a,b,c=args
                return {edge(a,b):1,edge(b,c):1,edge(a,c):-1}
            for line in rows:
                weight,*terms=line.split()
                w=int(weight)
                require(w>0)
                if len(terms)==1:
                    t,=terms
                    require(t[0]=='P')
                    a,b,c,d=[int(x,36) for x in t[1:]]
                    require(max(a,b,c,d)<n and len({a,b,c,d})==4)
                    for x,y,z,s in [(b,c,d,-1),(c,b,d,1),(d,b,c,1)]:
                        poly[tuple(sorted((edge(a,x),edge(y,z))))]+=s*w
                else:
                    x,y=terms
                    strict |= x[0]==y[0]=='C'
                    f,g=read(x),read(y)
                    for e,h in f.items():
                        for r,j in g.items():
                            poly[tuple(sorted((e,r)))]+=w*h*j
    require(strict and not any(poly.values()))
    # Extremizer: A^k C B^k. The Gram vectors for J-2D are
    # (+sqrt(a),-t), (-sqrt(a),-t), (0,1) for A,B,C respectively.
    t=Fraction(1,2*p)
    a=1-t*t
    b=(1+t)/2
    require(0<a<2*b and p*a+2*b==Fraction((2*p+1)**2,4*p))
    print(f'C{n}: {len(rows)} rows, {len(poly)} coefficients zero; sharp value {p*a+2*b}')
if __name__=='__main__':
    for n in map(int,sys.argv[1:] or (7,9,11,13,15)): verify(n)
