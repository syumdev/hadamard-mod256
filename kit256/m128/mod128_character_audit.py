"""Directly regenerate all eleven character witnesses, verify all nonzero shifts and full row-pairs."""
from pathlib import Path
import numpy as np, subprocess
from universal_mod64_audit import gs,cats
from cyclotomic_mod128 import primitive
from skew_core_reduction import UNKNOWN, threshold
from mod128_weighted_core import TARGETS
ROOT=Path(__file__).resolve().parent
PRIME={2396:(1,1),5308:(1,3),5468:(1,1),6332:(1,3),7516:(1,1)}
PRODUCT={2676:(3,223,[384,462,488,502]),3820:(5,191,[460,500,118,460]),4676:(7,167,[0,322,392,496]),5748:(3,479,[384,462,488,502]),6852:(3,571,[0,256,384,384])}

def words(N):
 if N in PRIME:
  a,b=PRIME[N];p=N//4;c=cats(p);P=np.where(c==2,-1,1);K=np.ones(p,dtype=np.int64);K[0]=-1
  return np.array([P]*a+[K]*b+[np.ones(p,dtype=np.int64)]*(4-a-b))
 if N in PRODUCT:
  p,q,ms=PRODUCT[N];x=np.arange(p*q);c=3*cats(p)[x%p]+cats(q)[x%q];return 1-2*((np.array(ms,dtype=np.int64)[:,None]>>c)&1)
 if N==3004:
  p=751;g=primitive(p);cat=np.zeros(p,dtype=np.int64);x=1
  for i in range(p-1):cat[x]=1+i%10;x=x*g%p
  V=1-2*((np.array([7,113,234,422],dtype=np.int64)[:,None]>>np.arange(11))&1);V[:,10]=1
  return V[:,cat]
 raise ValueError(N)

if __name__=='__main__':
 base=set()
 for a in range(4,128,8):
  b,T=threshold(128,a);base.update(range(a,T,128))
 assert len(base)==566
 new=set(TARGETS)-{2876};covered=set(PRIME)|set(PRODUCT)|new
 assert len(covered)==34 and (base&UNKNOWN)-covered=={2876}
 print('Finite ledger: 566 odd-length base orders, 531 ordinary Hadamard catalog, 34 explicit modular witnesses, 1 unresolved: 2876.',flush=True)
 import sys
 selected=[int(x) for x in sys.argv[1:] if x!='--shifts-only']
 for N in (selected or sorted(set(PRIME)|set(PRODUCT)|{3004})):
  W=words(N);assert W.shape==(4,N//4) and np.all(abs(W)==1)
  C=[int(np.sum(W*np.roll(W,t,axis=1))) for t in range(N//4)]
  assert C[0]==N and all(v%128==0 for v in C[1:]);print('N',N,'correlations',sorted(set(C)),flush=True)
  if '--shifts-only' in sys.argv:continue
  H=gs(W);assert H.shape==(N,N) and np.all(abs(H)==1)
  p=ROOT/'temp_mod128_character.bin';np.packbits(H<0,axis=1).tofile(p)
  subprocess.run([str(ROOT/'verify_packed'),str(N),str(p),'128'],check=True);p.unlink()
