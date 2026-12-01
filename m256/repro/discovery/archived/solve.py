import numpy as np, sympy as sp,itertools as it,json,pathlib,sys
P=pathlib.Path(__file__).parent
from base import paley

def need(x,msg):
 if not bool(x): raise ValueError(msg)
def seed(s):
 if sp.isprime(s-1) and (s-1)%4==3:return paley(s,'I',s-1)
 if sp.isprime(s//2-1) and (s//2-1)%4==1:return paley(s,'II',s//2-1)
 raise ValueError(s)
def corner(H,B,tries=10000):
 t=len(B);n=len(H);rng=np.random.default_rng(256)
 for attempt in range(tries):
  rows=rng.choice(n,t,replace=False);rs=rng.choice([-1,1],t);Q=H[rows]*rs[:,None];cols=[];cs=[];used=set();ok=True
  for j in np.argsort(-np.count_nonzero(B,axis=0)):
   ids=np.flatnonzero(B[:,j]);a=Q[ids];v=B[ids,j,None];good=np.flatnonzero(np.all(a==v,axis=0)|np.all(a==-v,axis=0));good=[int(i) for i in good if i not in used]
   if not good:ok=False;break
   k=good[0];used.add(k);cols.append((int(j),k));cs.append((int(j),int(Q[ids[0],k]*B[ids[0],j])))
  if ok:return dict(rows=rows.tolist(),rs=rs.tolist(),cols=[v for j,v in sorted(cols)],cs=[v for j,v in sorted(cs)],attempt=attempt)
 raise ValueError('corner not found')
def build(n, M, N, record=None):
 t=len(M);p=129;s=n-t*(p-1);H=seed(s);x=np.arange(p);chi=lambda q:np.array([0]+[1 if pow(j,(q-1)//2,q)==1 else -1 for j in range(1,q)],dtype=np.int64);D=np.where(x%3!=0,chi(3)[x%3],chi(43)[x%43]);need(np.array_equal(D,-D[(-x)%p]) and D.sum()==0,'D');corr=np.array([D@np.roll(D,j) for j in range(p)]);need(np.array_equal(corr,43*(x==0)+128*(x%3==0)-43),'D Gram')
 need(np.all(abs(N)<=1) and np.all(np.where(N!=0,abs(M)==1,np.isin(M,[-2,0,2]))),'support')
 need(np.array_equal(N@M.T,M@N.T),'mixed row');need(np.array_equal(N.T@M,M.T@N),'mixed col');need(np.all((M@M.T+43*N@N.T-s*np.eye(t,dtype=int))%256==0),'row');need(np.all((M.T@M+43*N.T@N-s*np.eye(t,dtype=int))%256==0),'col');need(np.all((N@N.T)%2==0) and np.all((N.T@N)%2==0),'subgroup defect')
 S=np.sign(M);rec=corner(H,S) if record is None else record
 rows,cols,rs,cs=[rec[k] for k in ['rows','cols','rs','cs']];H[rows]*=np.array(rs,dtype=np.int8)[:,None];H[:,cols]*=np.array(cs,dtype=np.int8)[None,:];H=H[np.ix_(rows+[i for i in range(s) if i not in set(rows)],cols+[i for i in range(s) if i not in set(cols)])];A=H[:t,:t].astype(np.int64);need(np.all((S==0)|(S==A)),'corner signs');print('corner',n,rec['attempt'],flush=True)
 K=np.repeat(A[None],p,axis=0);ii,jj=np.nonzero(N);K[:,ii,jj]=D[:,None]*N[ii,jj];K[0,ii,jj]=M[ii,jj];ii,jj=np.nonzero((N==0)&(M!=0));K[:,ii,jj]=-S[ii,jj];K[0,ii,jj]=S[ii,jj];need(np.all(abs(K)==1),'binary');L=K.sum(0)-A;need(np.all(L%128==0) and np.all((L//128).sum(0)%2==0) and np.all((L//128).sum(1)%2==0),'constant parity')
 for B,A0 in [(K,A),(K.transpose(0,2,1),A.T)]:
  for j in range(p):
   g=np.einsum('gik,gjk->ij',B,np.roll(B,j,axis=0));target=A0@A0.T-s*np.eye(t,dtype=int)+(s*np.eye(t,dtype=int) if j==0 else 0);need(np.all((g-target)%256==0),'shift Gram')
 print('local pass',n,flush=True);idx=(x[None,:]-x[:,None])%p;Kbig=K[idx].transpose(2,0,3,1).reshape(t*p,t*p).astype(np.int8);out=np.block([[Kbig,np.repeat(H[:t,t:],p,axis=0)],[np.repeat(H[t:,:t],p,axis=1),H[t:,t:]]]);need(out.shape==(n,n) and np.all(abs(out)==1),'matrix');
 for name,Z in [('rows',out),('columns',out.T)]:np.packbits(Z<0,axis=1,bitorder='little').tofile(P/f'{n}.{name}.packed')
 rec.update(N=n,s=s,M=M.tolist(),Dcoef=N.tolist());json.dump(rec,open(P/f'{n}.json','w'),indent=2);print('BUILT',n,flush=True)
if __name__=='__main__':
 z=json.load(open(P/'amicable.json'));A=np.array(z['A']);B=np.array(z['B']);X=np.array([[0,1],[1,0]]);J=np.array([[0,1],[-1,0]]);M=np.kron(J,A)+2*np.kron(np.eye(2,dtype=int),B);N=np.kron(X,A);build(7628,M,N,json.load(open(P/'7628.json')) if '--replay' in sys.argv else None)
