"""Standalone verifier of sparse weighted rank-16 inflation."""
import numpy as np,json,pathlib,sympy as sp,sys
P=pathlib.Path(__file__).parent

def need(x,msg):
 if not bool(x):raise ValueError(msg)
def mul(x,y):
 if len(x)==1:return x*y
 h=len(x)//2;a,b=x[:h],x[h:];c,d=y[:h],y[h:]
 def conj(v):return v*np.array([1]+[-1]*(len(v)-1),dtype=np.int64)
 return np.r_[mul(a,c)-mul(conj(d),b),mul(d,a)+mul(b,conj(c))]
def coeff():
 I=np.eye(8,dtype=np.int64);E=np.array([np.column_stack([mul(I[i],I[j]) for j in range(8)]) for i in range(8)]);need(np.all(np.sum(abs(E),axis=0)==1),'coeff support');return E

def factors(rec):
 p,t=rec['p'],rec['t'];need(rec['qs']==[1,p] and sp.isprime(p),'prime group');need(t==16,'rank');e=rec['es'][1];g=rec['gs'][1];c=np.zeros(p,int);x=1
 for i in range(p-1):c[x]=1+i%e;x=x*g%p
 need(x==1 and np.all(c[1:]!=0),'primitive root');need(np.array_equal(c, c[(-np.arange(p))%p]),'symmetric classes')
 E=coeff();I=np.eye(2,dtype=np.int64);J=np.array([[1,1],[1,-1]],dtype=np.int64);F=np.array([np.kron(E[i],I if z==1 else J) for i,(z,m) in enumerate(rec['terms'])]);W=np.array([1-2*((m>>c)&1) for z,m in rec['terms']],dtype=np.int64)
 need(np.all(W.sum(1)%128==1),'local row sums');need(np.all(np.sum(abs(F),axis=0)<=1),'disjoint supports')
 for i in range(8):
  for j in range(8):
   z=rec['terms'][i][0];target=2*z*np.eye(t,dtype=np.int64) if i==j else 0
   need(np.all(F[i]@F[j].T+F[j]@F[i].T==target),'coefficient row Gram');need(np.all(F[i].T@F[j]+F[j].T@F[i]==target),'coefficient col Gram')
 return F,W

def seed(s):
 q=s//2-1;need(sp.isprime(q) and q%4==1,'seed field');x=np.arange(q);chi=np.array([0]+[1 if pow(i,(q-1)//2,q)==1 else -1 for i in range(1,q)],dtype=np.int8);need(chi.sum()==0,'seed row sum');v=chi.astype(np.int64);need(all(v@np.roll(v,j)==-1 for j in range(1,q)),'seed correlation');C=np.ones((q+1,q+1),np.int8);C[0,0]=0;C[1:,1:]=chi[(x[None,:]-x[:,None])%q];I=np.eye(q+1,dtype=np.int8);return np.block([[C+I,C-I],[C-I,-C-I]])

def search(rec,tries=10000):
 F,W=factors(rec);B=F.sum(0);H=seed(rec['s']);n=len(H);t=len(B);rng=np.random.default_rng(20428)
 for k in range(tries):
  rows=rng.choice(n,t,replace=False);rs=rng.choice([-1,1],t).astype(np.int8);Q=H[rows]*rs[:,None];cs=[];cols=[];used=set();ok=True
  # Most constrained columns first; signs unrestricted.
  for j in np.argsort(-np.count_nonzero(B,axis=0)):
   ids=np.flatnonzero(B[:,j]);a=Q[ids];v=B[ids,j,None];good=np.flatnonzero(np.all(a==v,axis=0)|np.all(a==-v,axis=0));good=[int(i) for i in good if i not in used]
   if not good:ok=False;break
   col=good[0];used.add(col);cols.append((int(j),col));cs.append((int(j),int(Q[ids[0],col]*B[ids[0],j])))
  if ok:
   rec.update(rows=rows.tolist(),row_signs=rs.tolist(),cols=[v for j,v in sorted(cols)],col_signs=[v for j,v in sorted(cs)],attempt=k);print('CORNER FOUND',k,flush=True);return rec
 raise ValueError('no corner within search bound')

def verify(rec,write=False):
 N,s,p,t=[rec[k] for k in ('N','s','p','t')];need(N==s+t*(p-1) and (p-1)%128==0 and N%256==s%256,'size');F,W=factors(rec);B=F.sum(0);H=seed(s);rows=rec['rows'];cols=rec['cols'];rs=np.array(rec['row_signs'],np.int8);cs=np.array(rec['col_signs'],np.int8);need(len(set(rows))==len(set(cols))==t and np.all(abs(rs)==1) and np.all(abs(cs)==1),'corner indices');H[rows,:]*=rs[:,None];H[:,cols]*=cs[None,:];rr=rows+[i for i in range(s) if i not in set(rows)];cc=cols+[i for i in range(s) if i not in set(cols)];H=H[np.ix_(rr,cc)];A=H[:t,:t].astype(np.int64);need(np.all((B==0)|(B==A)),'sign support');K=np.einsum('g,ij->gij',np.ones(p,dtype=np.int64),A);v=np.arange(p)
 for f,w in zip(F,W):
  i,j=np.nonzero(f);K[:,i,j]=w[:,None]*f[i,j]
 need(np.all(abs(K)==1),'binary patch');R=K.sum(0);L=R-A;need(np.all(L%128==0) and np.all((L//128).sum(0)%2==0) and np.all((L//128).sum(1)%2==0),'constant compatibility');I=np.eye(t,dtype=np.int64)
 hist={};corr=np.array([sum(z*np.dot(w,w[(v+j)%p]) for (z,m),w in zip(rec['terms'],W)) for j in range(p)]);need(np.all((corr[0]-corr[1:]-s)%256==0),'scalar gram');print('CORRELATIONS',dict(zip(*[a.tolist() for a in np.unique(corr[1:],return_counts=True)])),flush=True)
 # Direct exact local row and column Gram checks at all shifts, independent of weighted formula.
 for j in range(p):
  G=np.einsum('gik,gjk->ij',K,K[(v+j)%p],dtype=np.int64);T=A@A.T-s*I+(s*I if j==0 else 0);need(np.all((G-T)%256==0),'patch row Gram shift '+str(j))
  G=np.einsum('gki,gkj->ij',K,K[(v+j)%p],dtype=np.int64);T=A.T@A-s*I+(s*I if j==0 else 0);need(np.all((G-T)%256==0),'patch col Gram shift '+str(j))
 print('PASS',N,'all exact patch checks in each direction',p*t*t,flush=True)
 if write:
  # Stream packed rows, avoid holding full matrix. Transpose orientation built independently.
  for name,K0,H0 in [('rows',K,H),('columns',K.transpose(0,2,1),H.T)]:
   with open(P/f'{N}.{name}.packed','wb') as f:
    for i in range(t):
     for st in range(0,p,128):
      z=np.arange(st,min(st+128,p));ix=(v[None,:]-z[:,None])%p;blk=K0[ix,i,:].transpose(0,2,1).reshape(len(z),t*p);a=np.concatenate((blk,np.repeat(H0[i:i+1,t:],len(z),axis=0)),axis=1);need(a.shape[1]==N,'row length');np.packbits(a<0,axis=1,bitorder='little').tofile(f)
    for st in range(t,s,128):
     a=H0[st:min(st+128,s)];out=np.concatenate((np.repeat(a[:,:t],p,axis=1),a[:,t:]),axis=1);np.packbits(out<0,axis=1,bitorder='little').tofile(f)
  print('BUILT',N,flush=True)
if __name__=='__main__':
 rec=json.load(open(P/'weighted_direct_candidates.json'))['20428']
 if '--search' in sys.argv:rec=search(rec);json.dump(rec,open(P/'direct_20428.json','w'),indent=2)
 else:rec=json.load(open(P/'direct_20428.json'))
 verify(rec,'--write' in sys.argv)
