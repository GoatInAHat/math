"""Independent integer-only verification. Run without -O. No solver dependencies."""
import itertools as it, json
from collections import Counter
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError('assertions required')
V = range(12)
P = list(it.combinations(V,2))
E = [(0,1),(0,5),(0,7),(0,8),(0,11),(1,2),(1,5),(1,6),(1,8),(2,3),
     (2,6),(2,8),(2,9),(3,4),(3,6),(3,9),(3,10),(4,5),(4,6),(4,10),
     (4,11),(5,6),(5,11),(7,8),(7,9),(7,10),(7,11),(8,9),(9,10),(10,11)]
def pair(i,j):
    return tuple(sorted((i,j)))
def autos(g=()):
    if len(g)==12:
        yield g
    for x in V:
        if x not in g and all(((i,len(g)) in E)==(pair(y,x) in E) for i,y in enumerate(g)):
            yield from autos(g+(x,))

B,L,terms=json.loads(Path(__file__).with_name('cert.json').read_text())
B=Fraction(B)
assert B==Fraction(1023,50) and type(L)==int and L>0
S=[int(p in E) for p in P]
def slack(ids):
    assert len(ids) in (1,3) and all(1<=abs(i)<=66 for i in ids)
    a=[P[i-1] for i in ids if i>0]
    b=[P[-i-1] for i in ids if i<0]
    if len(ids)==1:
        assert not b
    else:
        assert len(a)==2 and len(b)==1 and a[0]!=a[1] and set(b[0])==set(a[0])^set(a[1])
    return [int(p in a)-int(p in b) for p in P]

C=Counter()
def add(k,x,y):
    assert len(x)==len(y)==66
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                if b:C[pair(i,j)]+=k*a*b
def unit(i,j):
    return [int(p==pair(i,j)) for p in P]
add(L,S,S)
for k,(kind,*args) in terms:
    assert type(k)==int and k>0 and all(type(v)==int for a in args for v in (a if type(a)==list else [a]))
    if kind=='T':
        x,y=args
        add(k,slack(x),slack(y))
    elif kind=='M':
        w,y=args
        assert len(w)==12 and min(w)>=0 and sum(w)>0
        x=[B.denominator*sum(w)**2*s-4*B.numerator*w[i]*w[j] for (i,j),s in zip(P,S)]
        add(k,x,slack(y))
    elif kind=='S':
        x,=args
        add(k,x,x)
    else:
        assert kind=='P' and set(args)<=set(V) and len(set(args))==4
        a,b,c,d=args
        add(k,unit(a,c),unit(b,d))
        add(k,unit(a,d),unit(b,c))
        add(-k,unit(a,b),unit(c,d))
total=Counter()
A=list(autos())
assert len(A)==120
for g in A:
    idx=[P.index(pair(g[i],g[j])) for i,j in P]
    for (i,j),v in C.items():total[pair(idx[i],idx[j])]+=v
assert all(total[m]==0 for m in it.combinations_with_replacement(range(66),2))
print('OK:',B,'|',len(A),'automorphisms | 2211 coefficients |',Counter(t[0] for k,t in terms))
