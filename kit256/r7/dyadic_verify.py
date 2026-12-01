import numpy as np, json, pathlib,sys
from verify import group,paley,seed_corner
P=pathlib.Path(__file__).parent

def skew(t):
 if t==1:return np.ones((1,1),dtype=np.int8)
 H=skew(t//2);return np.block([[H,H],[-H.T,H.T]])

def patch(rec,build=False):
 p,a,b,t,h=map(rec.get,('p','a','b','t','h'));assert t==2*h and h%2==0 and p%128==1
 da,ca,ra=group(a);db,cb,rb=group(b);cat=(3*ca[:,None]+cb[None,:]).ravel();W=np.array([1-2*((m>>cat)&1) for m in rec['masks']],dtype=np.int64);r=W.sum(axis=1)%256;assert list(r)==rec['row_sums'] and all(x in (1,129) for x in r) and r[1]==r[2]
 rev=(ra[:,None]*b+rb[None,:]).ravel();assert np.array_equal(W[1:],W[1:,rev]);corr=np.zeros(p,dtype=np.int64)
 for i in range(a):
  for j in range(b):
   perm=(da[i,:,None]*b+db[j,None,:]).ravel();corr[i*b+j]=np.dot([h,h-1,1],np.sum(W*W[:,perm],axis=1))
 assert corr[0]==t*p and np.all((corr[1:]-(t-rec['residue']))%256==0)
 if not build:return
 H=skew(h);S=H-np.eye(h,dtype=np.int8);assert np.array_equal(S.T,-S) and np.array_equal(H.astype('int64')@H.T,h*np.eye(h,dtype='int64'))
 idx=(da[:,None,:,None]*b+db[None,:,None,:]).reshape(p,p);w,v,z=[x[idx].astype(np.int8) for x in W];I=np.eye(h,dtype=np.int8)
 return np.block([[np.kron(H,w),np.kron(S,v)+np.kron(I,z)],[np.kron(S,v)-np.kron(I,z),np.kron(H.T,w.T)]])

def main():
 data=json.load(open(P/'dyadic_candidates.json'));verified={}
 for N,rec in data.items():
  N=int(N);t,p,s=map(rec.get,('t','p','s'));assert N==s+t*(p-1) and s%256==rec['residue'];patch(rec);print('PASS PATCH',N,t,p,flush=True)
  if t>8:continue # require explicit seed corner for larger rank; not yet certified
  H=seed_corner(paley(s,*rec['seed']),skew(t));K=patch(rec,True);X=np.block([[K,np.repeat(H[:t,t:],p,axis=0)],[np.repeat(H[t:,:t],p,axis=1),H[t:,t:]]]);assert X.shape==(N,N) and np.all(np.abs(X)==1)
  for name,A in [('rows',X),('columns',X.T)]:np.packbits(A<0,axis=1,bitorder='little').tofile(P/f'{N}.{name}.packed')
  verified[N]=rec;print('BUILT',N,flush=True)
 json.dump(verified,open(P/'dyadic_verified.json','w'),indent=2)
if __name__=='__main__':main()
