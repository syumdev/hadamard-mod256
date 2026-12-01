"""Independent full row-pair replay for the four modulus-256 witnesses."""
import numpy as np,subprocess
from pathlib import Path
from universal_mod64_audit import cats
ROOT=Path(__file__).resolve().parent
PRODUCT={4676:(7,167,[324,396,232,342]),7924:(7,283,[68,68,322,396]),9716:(7,347,[0,4,256,338])}

def words(N):
 if N==2396:
  p=599;x=np.arange(p);c=cats(p);P=np.where(c==2,-1,1);K=np.ones(p,dtype=np.int64);K[0]=-1
  return np.array([P,K,np.ones(p,dtype=np.int64),np.ones(p,dtype=np.int64)])
 p,q,ms=PRODUCT[N];x=np.arange(p*q);c=3*cats(p)[x%p]+cats(q)[x%q];return 1-2*((np.array(ms,dtype=np.int64)[:,None]>>c)&1)

def packed_gs(V,path):
 # A,B,C,D circulants; directly index R and transpose, no dense matrix multiplication.
 # tuples: (word, sign, type) type 0 = circulant, 1 = X R, 2 = X^T R.
 blocks=[[(0,1,0),(1,-1,1),(2,-1,1),(3,-1,1)],[(1,1,1),(0,1,0),(3,-1,2),(2,1,2)],[(2,1,1),(3,1,2),(0,1,0),(1,-1,2)],[(3,1,1),(2,-1,2),(1,1,2),(0,1,0)]]
 n=V.shape[1];j=np.arange(n)[None,:]
 with open(path,'wb') as f:
  for group in blocks:
   for lo in range(0,n,128):
    i=np.arange(lo,min(n,lo+128))[:,None];cols=[(j-i)%n,(-j-i)%n,(j+i)%n]
    R=np.hstack([s*V[a,cols[t]] for a,s,t in group]);assert np.all(abs(R)==1)
    np.packbits(R<0,axis=1).tofile(f)

if __name__=='__main__':
 import sys
 for N in map(int,sys.argv[1:] or [2396,*PRODUCT]):
  V=words(N);assert V.shape==(4,N//4);C=[int(np.sum(V*np.roll(V,t,axis=1))) for t in range(V.shape[1])];assert C[0]==N and all(c%256==0 for c in C[1:]);print('order',N,'exact correlations',sorted(set(C)),flush=True)
  path=ROOT/f'temp_mod256_{N}.bin';packed_gs(V,path);subprocess.run([str(ROOT/'verify_packed_native'),str(N),str(path),'256'],check=True);path.unlink()
