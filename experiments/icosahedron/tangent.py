"""Upper bound on derivatives via sampled (active) linearized constraints."""
from search import *
from scipy.optimize import linprog
from lower import scenarios
opts=scenarios()
labels=opts[0]
perms=np.array([[a[i] for i in range(12)] for a in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()])
print("automorphism count",len(perms))
print("covered",sum(any(np.array_equal(l[:,None]==l[None,:],v[:,None]==v[None,:]) for l in labels[perms])for v in opts))
p=(labels[ii]!=labels[jj]).astype(int)
I=np.eye(66,dtype=int)
T=I[tri[:,0]]-I[tri[:,1]]-I[tri[:,2]]
a,b,c,d,e,f=Q.T
B=I[a]+I[b]-I[c]-I[d]-I[e]-I[f]
B=B[B@p==0]*p
P=(I[a]*p[b,None]+I[b]*p[a,None]-I[c]*p[d,None]-I[d]*p[c,None]-I[e]*p[f,None]-I[f]*p[e,None])
P=P[P@p==0]
X=np.array([sum((I[:12,:12][list(args)].sum(axis=0) for args in blocks))for blocks in it.product(*(it.combinations_with_replacement(np.where(labels==i)[0],3)for i in range(3)))])
C=X[:,ii]*X[:,jj]
A=np.vstack([T[T@p==0],B,P,C,-I[p==0]]).astype(int)
import json
from fractions import Fraction
from pathlib import Path
certificate=Path(__file__).with_name('tangent.json')
if certificate.exists():
 data=json.loads(certificate.read_text())
 w=[Fraction(data.get(str(i),'0')) for i in range(len(A))]
 q=Fraction(-1,9)
else:
 r=linprog(-edges,A,np.zeros(len(A)),[1-p],[1],bounds=(None,None))
 assert r.success
 w=[Fraction(-float(x)).limit_denominator(10**6) for x in r.ineqlin.marginals]
 q=Fraction(-r.fun).limit_denominator(10**6)
 certificate.write_text(json.dumps({str(i):str(x) for i,x in enumerate(w)if x},indent=2))
if __name__=='__main__':
 assert min(w)>=0 and np.all(np.array(w,dtype=object)@A+q*(1-p).astype(object)==edges.astype(int))
 print('exact tangent optimum upper bound',q)
 assert q==Fraction(-1,9)
 start=len(T[T@p==0])
 k=sum(w[start:start+len(B)+len(P)])
 assert k==Fraction(305,36)
 print('nonlinear dual mass',k,'certified radius',1/(144*k))
 assert len(perms)==120
 assert all(any(np.array_equal(l[:,None]==l[None,:],v[:,None]==v[None,:]) for l in labels[perms])for v in opts)
 # Check all active quadratics vanish identically on the block-constant slice.
 for u in it.product((1,2,3),repeat=3):
  h=np.array([0 if labels[i]==labels[j] else u[3-labels[i]-labels[j]] for i,j in zip(ii,jj)])
  def bn(t):return t[a]**2+t[b]**2-t[c]**2-t[d]**2-t[e]**2-t[f]**2
  def pt(t):return t[a]*t[b]-t[c]*t[d]-t[e]*t[f]
  assert not bn(h)[bn(p)==0].any()
  assert not pt(h)[pt(p)==0].any()
