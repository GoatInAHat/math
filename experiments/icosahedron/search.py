"""Numerical probes only; normalization uses iterative maximization over the simplex."""
from scan import *
from scipy.optimize import minimize
from scipy.spatial.distance import pdist,squareform
ii,jj=np.triu_indices(12,1)
edges=(D[ii,jj]==1).astype(float)
rng=np.random.default_rng(132)
idx=squareform(np.arange(66))
quad=np.array([[idx[a,b],idx[c,d],idx[a,c],idx[b,d],idx[a,d],idx[b,c]] for a,b,c,d in it.combinations(range(12),4)])
Q=np.vstack([np.roll(quad,2*i,axis=1) for i in range(3)])
tri=np.array([[idx[a,b],idx[a,c],idx[b,c]]for a,b in zip(ii,jj)for c in range(12)if c not in(a,b)])
def cp(x,many=1):
 A=squareform(x)
 best=-1
 for i in range(many):
  u=np.ones(12)/12 if i==0 else rng.dirichlet(np.ones(12))
  z=minimize(lambda p:(-p@A@p,-2*A@p),u,jac=True,method='SLSQP',constraints=dict(type='eq',fun=lambda p:p.sum()-1,jac=lambda p:np.ones(12)),bounds=[(0,1)]*12,options={'ftol':1e-13})
  if -z.fun>best:best=-z.fun; p=z.x
 return 2*best,4*p[ii]*p[jj]
def emb(y,tree=False):
 y=y.reshape(12,-1)
 a=y[ii]-y[jj]
 if tree:
  diff=labels[ii]!=labels[jj]
  a=np.where(diff,np.abs(y[ii])+np.abs(y[jj]),a)
 x=np.sqrt((a*a).sum(1)+1e-16)
 c,w=cp(x)
 v=x@edges/c
 h=((v*w-edges)/c/x)[:,None]*a
 grad=np.zeros_like(y)
 np.add.at(grad,ii,np.where(diff,np.sign(y[ii]),1)*h if tree else h)
 np.add.at(grad,jj,np.where(diff,np.sign(y[jj]),-1)*h if tree else -h)
 return -v,grad.ravel()
def relax(x):
 cuts=[cp(x)[1]]
 for stage in range(22):
  A=np.array(cuts)
  def penalty(t):
   c=1.8**stage*40
   g=-edges.copy()
   E=-t@edges
   v=np.maximum(A@t-1,0)
   E+=c*(v@v)
   g+=2*c*(v@A)
   a,b,d=t[tri.T]
   v=np.maximum(a-b-d,0)
   E+=c*(v@v)
   for i,j in zip(tri.T,[1,-1,-1]):g+=np.bincount(i,2*c*j*v,66)
   a,b,d,e,f,h=t[Q.T]
   v=np.maximum(a*b-d*e-f*h,0)
   u=np.maximum(a*a+b*b-d*d-e*e-f*f-h*h,0)
   E+=c*(v@v+u@u)
   for i,j,k in zip(Q.T,[b,a,e,d,h,f],[1,1,-1,-1,-1,-1]):g+=np.bincount(i,2*c*k*(v*j+2*t[i]*u),66)
   return E,g
  x=minimize(penalty,x,jac=True,bounds=[(0,1)]*66,method='L-BFGS-B',options={'maxiter':120,'ftol':1e-14}).x
  for _ in range(4):
   c,w=cp(x,2);cuts.append(w)
 c,_=cp(x,25)
 a,b,d,e,f,h=x[Q.T];s,t,r=x[tri.T]
 print('relax est',x@edges/c,'max residual',max(np.max(a*b-d*e-f*h),np.max(a*a+b*b-d*d-e*e-f*f-h*h),np.max(s-t-r)))
 if x@edges/c>20.2501:np.save('candidate'+str(run),x/c)
if __name__=='__main__':
 for run in range(40):
  dim=[2,3,4,5][run%4]
  labels=rng.integers(0,3,(12,dim))
  tree=run%3==2
  z=minimize(emb,rng.normal(size=12*dim),args=(tree,),jac=True,method='L-BFGS-B',options={'maxiter':180})
  print(run,'tree' if tree else 'Euclidean',-z.fun)
  y=z.x.reshape(12,-1)
  a=y[ii]-y[jj]
  if tree:a=np.where(labels[ii]!=labels[jj],np.abs(y[ii])+np.abs(y[jj]),a)
  x=np.linalg.norm(a,axis=1)
  if run%2:x=rng.uniform(.05,1,66)
  relax(x/cp(x)[0])
