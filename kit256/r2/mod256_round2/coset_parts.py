import numpy as np,sympy as sp,sys,json
# K = Z2^2 (or cyclic Z4); S = Z_p (p prime); group K x S.
def part(p,kind='klein',d=2):
 k=4;g=int(sp.primitive_root(p));c=np.zeros(p,dtype=int);a=1
 for j in range(p-1):c[a]=1+j%d;a=a*g%p
 nc=d+1;ncat=k*nc;m=k*p;cats=np.arange(k)[:,None]*nc+c[None,:];cnt=np.bincount(cats.ravel(),minlength=ncat);tabs=[];target=[]
 for h in range(k):
  hidx=np.arange(k)^h if kind=='klein' else (np.arange(k)+h)%k
  for j in range(nc):
   if h==j==0:continue
   t=int(np.flatnonzero(c==j)[0]);D=np.roll(cats[hidx],-t,axis=1);T=np.bincount((ncat*cats+D).ravel(),minlength=ncat*ncat);tabs.append(T);target.append((-m-3 if h==0 else 1-m)%64)
 return cats,cnt,tabs,target
if __name__=='__main__':
 p=int(sys.argv[1]);kind=sys.argv[2];d=int(sys.argv[3]);c,cnt,tabs,target=part(p,kind,d);m=c.size;k=len(cnt)
 print(m,k,kind,*cnt,*target,*[int(x) for t in tabs for x in t])
