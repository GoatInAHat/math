from rigid import *
from fractions import Fraction
import math
obj=np.array([int(D[i,j]==1)for i,j in pairs])
A=np.array(T+[4*w for w in W],dtype=int)
def dual(v):
 from scipy.optimize import linprog
 r=linprog(-v,A.tolist()+[(-obj).tolist()],[0]*60+[49]*12+[-20.99],bounds=(None,None))
 *p,k=[Fraction(-float(x)).limit_denominator(5000000) for x in r.ineqlin.marginals]
 N=math.lcm(k.denominator,*(f.denominator for f in p))
 m=np.array([int(f*N) for f in p],dtype=object)
 assert np.all(m@A==int(N*k)*obj.astype(int)+N*v.astype(int))
 print(k,float(k),N,max(m),Fraction(49*sum(m[60:]),N)-21*k)
 return int(k*N),N,m
def ds(i,j):return f'd {min(i,j)} {max(i,j)}'
def plus(xs):return ' + '.join(xs)
def wheel(a,v):return f"4 * (2 * ({plus(f'd {a} {b}' for b in v)}) + {plus(f'd {b} {c}' for b,c in it.combinations(v,2))})"
ts=[(i,j,k) for i,j in pairs if D[i,j]==1 for k in range(12) if D[i,k]==D[k,j]==2]
def proof(i):
 if i<60:
  a,b,c=ts[i]
  return f'(h.t{a}_{b}_{c})'
 return f'(h.w{i-60})'
def sumproof(xs):
 if len(xs)==1:return xs[0]
 n=len(xs)//2
 return f'(joinI {sumproof(xs[:n])}\n      {sumproof(xs[n:])})'
f=open('Icosa.lean','w')
def out(s):print(s,file=f)
out('''import Std
open Lean.Grind Std
namespace Icosa
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
abbrev V := Fin 12
def total (d : V → V → R) : R :=
  '''+plus(ds(i,j) for i,j in pairs if D[i,j]==1)+'''
structure Tests (d : V → V → R) : Prop where''')
for a,b,c in ts:
 out(f'  t{a}_{b}_{c} : {ds(a,b)} ≤ {ds(a,c)} + {ds(b,c)}')
for a in range(12):
 v=sorted(g[a])
 w=wheel(a,v)
 for b in v:w=w.replace(f'd {a} {b} ',ds(a,b)+' ').replace(f'd {a} {b})',ds(a,b)+')')
 out(f'  w{a} : {w} ≤ 49')
out('''
private theorem joinI {a b c e : R} (h : a ≤ b) (k : c ≤ e) : a+c ≤ b+e := by grind
private theorem scaleI (n : R) (p : 0 ≤ n) {a b : R} (h : a ≤ b) : n*a ≤ n*b :=
  OrderedRing.mul_le_mul_of_nonneg_left h p
variable {d : V → V → R}
''')
for i,j,s,t in [(0,1,-1,554),(4,6,-1,554),(1,6,-1,554),(0,4,1,472),(0,6,1,472),(1,4,-1,248)]:
 k,n,m=dual(s*e(i,j))
 assert min(m)>=0
 bound=f'{t} ≤ 1000 * d {i} {j}' if s<0 else f'1000 * d {i} {j} ≤ {t}'
 out(f'''private theorem b{i}_{j} (h : Tests d) (hS : 2097 < 100 * total d) : {bound} := by
  have aux := '''+sumproof([f'(scaleI ({x} : R) (by grind) {proof(r)})'for r,x in enumerate(m)if x])+'''
  unfold total at hS
  grind only
''')
w=554*(-e(0,1)-e(4,6))+472*e(1,6)+554*e(0,4)+248*e(0,6)+472*e(1,4)
k,n,m=dual(w)
print('margin',1000*(Fraction(2097,100)*k-49*sum(m[60:]))/n-554**2+472*(554+248))
assert min(m)>=0
out('''private theorem combo (h : Tests d) (hS : 2097 < 100 * total d) :
    554*554 + 1000*(472*d 1 6 + 554*d 0 4 + 248*d 0 6 + 472*d 1 4) <
      472*(554+248) + 1000*(554*d 0 1 + 554*d 4 6) := by
  have aux := '''+sumproof([f'(scaleI ({x} : R) (by grind) {proof(r)})'for r,x in enumerate(m)if x])+'''
  unfold total at hS
  grind only
private theorem diff {a b : R} (h : a ≤ b) : 0 ≤ b-a := by grind
theorem bound (h : Tests d)
    (pt : d 0 1 * d 4 6 ≤ d 0 4 * d 1 6 + d 0 6 * d 1 4) :
    100 * total d ≤ 2097 := by
  apply Classical.byContradiction
  intro hn
  have hS : 2097 < 100 * total d := by grind
  have l := OrderedRing.mul_nonneg (diff (b0_1 h hS)) (diff (b4_6 h hS))
  have u := OrderedRing.mul_nonneg (diff (b0_4 h hS)) (diff (b1_6 h hS))
  have v := OrderedRing.mul_nonneg (diff (b0_6 h hS)) (diff (b1_4 h hS))
  have hs := joinI (joinI l u) v
  have eqn (a b c x y z : R) :
      (1000*a-554)*(1000*b-554) + (472-1000*x)*(1000*c-554) + (472-1000*y)*(1000*z-248) =
      1000000*(a*b) - 1000000*(x*c + y*z) + (554*554 + 1000*(472*c + 554*x + 248*y + 472*z)) -
        (472*(554+248) + 1000*(554*a + 554*b)) := by grind
  rw [eqn] at hs
  have hc := combo h hS
  grind only
#print axioms bound
end Icosa''')
def rev(xs):
 r=', '.join(f'sym {i} {j}' for i,j in xs if i>j)
 return f'simpa only [{r}] using ' if r else 'exact '
out('''
namespace Icosa
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem icosahedron (d : V → V → R)
    (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d j k)
    (pt : ∀ i j k l, d i j * d k l ≤ d i k * d j l + d i l * d j k)
    (wheel : ∀ a b c e f g, '''+wheel('a','bcefg')+''' ≤ 49) :
    100 * total d ≤ 2097 := by
  apply bound _ (pt 0 1 4 6)
  constructor''')
for a,b,c in ts:out(f'  · {rev([(a,c),(b,c)])}tri {a} {b} {c}')
for a in range(12):
 v=sorted(g[a])
 out(f'  · {rev([(a,b)for b in v])}wheel {a} '+ ' '.join(map(str,v)))
out('''#print axioms icosahedron
end Icosa''')
out('''
namespace Icosa
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def mass : List (V × R) → R
  | [] => 0
  | (_, w) :: t => w + mass t
def row (d : V → V → R) (i : V) : List (V × R) → R
  | [] => 0
  | (j, w) :: t => w * d i j + row d i t
def energy (d : V → V → R) (s : List (V × R)) : List (V × R) → R
  | [] => 0
  | (i, w) :: t => w * row d i s + energy d s t

/-- Copositivity of J - 2d in weighted-list form; repeated indices add their masses. -/
def Copositive (d : V → V → R) : Prop :=
  ∀ s : List (V × R), (∀ p ∈ s, 0 ≤ p.2) → 2 * energy d s s ≤ mass s * mass s

set_option maxHeartbeats 2000000 in
theorem upper (d : V → V → R) (diag : ∀ i, d i i = 0)
    (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j)
    (pt : ∀ i j k l, d i j * d k l ≤ d i k * d j l + d i l * d j k)
    (cop : Copositive d) : 100 * total d ≤ 2097 := by
  apply icosahedron d sym _ pt
  · intro a b c e f g
    have h := cop [(a,2), (b,1), (c,1), (e,1), (f,1), (g,1)] (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil] at hp
      grind)
    simp only [energy, row, mass, diag, '''+', '.join(f'sym {j} {i}' for i,j in it.combinations('abcefg',2))+'''] at h
    grind only
  · intro i j k
    rw [sym j k]
    exact tri i j k
#print axioms upper
end Icosa''')
