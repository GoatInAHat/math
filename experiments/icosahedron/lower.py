from scan import *
from fractions import Fraction
def scenarios():
 E=np.array(list(g.edges()))
 X=np.array(list(it.product(range(3),repeat=11)),np.int8)
 X=np.column_stack([np.zeros(len(X),np.int8),X])
 sums=X[:,E[:,0]]+X[:,E[:,1]]
 diff=X[:,E[:,0]]!=X[:,E[:,1]]
 counts=np.column_stack([((sums==k)&diff).sum(axis=1) for k in (1,2,3)])
 def psi(t):
  a,b,c=sorted(map(int,t),reverse=True)
  return a+b+(Fraction(max((a+b)*c-a*b,0)**2,4*a*b*c) if c else 0)
 values={t:psi(t) for t in set(map(tuple,counts))}
 best=max(values.values())
 bestX=X[[values[tuple(t)]==best for t in counts]]
 print(best,len(bestX),bestX[0],set(t for t,v in values.items()if v==best))
 assert best==Fraction(81,4)
 return bestX
if __name__=='__main__':scenarios()
