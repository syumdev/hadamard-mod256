import numpy as np, sympy as sp, itertools, json, pathlib, sys
P=pathlib.Path(__file__).parent

def group(q):
 if sp.isprime(q):
  x=np.arange(q,dtype=np.int64);diff=(x[None,:]-x[:,None])%q
  square=set(int(y*y%q) for y in range(1,q));cat=np.array([0 if y==0 else 1 if y in square else 2 for y in range(q)])
  return diff,cat,(-x)%q
 if q==27:
  digits=np.array([(x%3,x//3%3,x//9) for x in range(27)],dtype=np.int64);powers=np.array([1,3,9]);diff=((digits[None,:,:]-digits[:,None,:])%3)@powers; rev=((-digits)%3)@powers
  squares=set()
  for v in digits[1:]:
   prod=np.convolve(v,v)
   for k in [4,3]:prod[k-2]+=prod[k];prod[k-3]-=prod[k]
   squares.add(int((prod[:3]%3)@powers))
  assert len(squares)==13 and 0 not in squares
  return diff,np.array([0 if y==0 else 1 if y in squares else 2 for y in range(q)]),rev
 if q in (9,25):
  prime=int(q**.5);d=next(i for i in range(2,prime) if pow(i,(prime-1)//2,prime)==prime-1);digits=np.array([(i%prime,i//prime) for i in range(q)]); powers=np.array([1,prime]); diff=((digits[None,:,:]-digits[:,None,:])%prime)@powers; rev=((-digits)%prime)@powers
  squares={int(((x*x+d*y*y)%prime)+prime*((2*x*y)%prime)) for x,y in digits[1:]};assert len(squares)==(q-1)//2
  return diff,np.array([0 if y==0 else 1 if y in squares else 2 for y in range(q)]),rev
 raise ValueError(q)

def words(rec):
 a,b=rec['a'],rec['b'];da,ca,ra=group(a);db,cb,rb=group(b);p=a*b
 cat=(3*ca[:,None]+cb[None,:]).ravel();W=np.array([1-2*((m>>cat)&1) for m in rec['masks']],dtype=np.int64)
 assert all(x%256==rec['r'] for x in W.sum(axis=1))
 corr=np.zeros(p,dtype=np.int64)
 for i in range(a):
  for j in range(b):
   perm=(da[i,:,None]*b+db[j,None,:]).ravel();corr[i*b+j]=np.sum(W*W[:,perm])
 assert corr[0]==rec['t']*p and np.all((corr[1:]-(rec['t']-rec['residue']))%256==0)
 return W,da,db,ra,rb,dict(zip(*[x.tolist() for x in np.unique(corr[1:],return_counts=True)]))

def array(A,R):
 if len(A)==2:
  a,b=A;return np.block([[a,-b[:,R]],[b[:,R],a]])
 a,b,c,d=A
 return np.block([[a,-b[:,R],-c[:,R],-d[:,R]],[b[:,R],a,-d.T[:,R],c.T[:,R]],[c[:,R],d.T[:,R],a,-b.T[:,R]],[d[:,R],-c.T[:,R],b.T[:,R],a]])

def corner(t):return array([np.ones((1,1),dtype=np.int8)]*t,np.array([0]))

def paley(s,typ,q):
 assert sp.isprime(q)
 chi=np.array([0]+[1 if pow(i,(q-1)//2,q)==1 else -1 for i in range(1,q)],dtype=np.int8)
 Q=chi[(np.arange(q)[None,:]-np.arange(q)[:,None])%q];I=np.eye(q,dtype=np.int8)
 if typ=='I':
  assert q%4==3 and s==q+1
  H=np.ones((s,s),dtype=np.int8);H[1:,0]=-1;H[1:,1:]=Q+I
 else:
  assert q%4==1 and s==2*(q+1)
  C=np.ones((q+1,q+1),dtype=np.int8);C[0,0]=0;C[1:,1:]=Q;I=np.eye(q+1,dtype=np.int8)
  H=np.block([[C+I,C-I],[C-I,-C-I]])
 assert np.all(np.abs(H)==1);return H

def seed_corner(H,A):
 t=len(A);n=len(H)
 for rs in itertools.product([1,-1],repeat=t-1):
  signs=np.array((1,*rs),dtype=np.int8);rows=H[:t]*signs[:,None];norm=rows*rows[0];cols=[]
  for j in range(t):
   tgt=A[:,j]*A[0,j];hits=np.flatnonzero(np.all(norm==tgt[:,None],axis=0))
   if not len(hits):break
   cols.append(int(hits[0]))
  if len(cols)==t and len(set(cols))==t:
   H[:t]*=signs[:,None];order=cols+[j for j in range(n) if j not in cols];H=H[:,order];H[:,:t]*=(H[0,:t]*A[0])[None,:];assert np.array_equal(H[:t,:t],A);return H
 raise AssertionError('corner missing')

def full(rec):
 W,da,db,ra,rb,hist=words(rec);t,p,s=rec['t'],rec['p'],rec['s'];N=rec['N'];assert N==s+t*(p-1)
 H=seed_corner(paley(s,*rec['seed']),corner(t));R=(ra[:,None]*rec['b']+rb[None,:]).ravel();index=(da[:,None,:,None]*rec['b']+db[None,:,None,:]).reshape(p,p)
 K=array([w[index].astype(np.int8) for w in W],R)
 B=np.repeat(H[:t,t:],p,axis=0);C=np.repeat(H[t:,:t],p,axis=1);Hnew=np.block([[K,B],[C,H[t:,t:]]]);assert Hnew.shape==(N,N) and np.all(np.abs(Hnew)==1)
 for name,X in [('rows',Hnew),('columns',Hnew.T)]:np.packbits(X<0,axis=1,bitorder='little').tofile(P/f'{N}.{name}.packed')
 return hist

def main():
 data=json.load(open(P/'patch_candidates.json')); verified=[]
 for ns,rec in data.items():
  N=int(ns);p,t,s=rec['p'],rec['t'],rec['s'];assert N==s+t*(p-1) and (p-1)%128==0 and (N-s)%256==0 and s%256==rec['residue'] and t%2==0
  typ,q=rec['seed'];assert sp.isprime(q) and ((typ=='I' and q%4==3 and s==q+1) or (typ=='II' and q%4==1 and s==2*(q+1)))
  _,_,_,_,_,hist=words(rec);print('PASS LOCAL',N,'seed',s,'patch',t,p,'hist',hist,flush=True);verified.append(N)
 json.dump(verified,open(P/'verified_orders.json','w'))
 for N in map(int,sys.argv[1:]):print('BUILT FULL',N,full(data[str(N)]),flush=True)
if __name__=='__main__':main()
