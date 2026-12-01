import itertools as it, numpy as np, sys
n=int(sys.argv[1]); k=int(sys.argv[2]); R=range(-4,5)
# symmetric kxk integer T with T^2 = n I
vals=list(R); found=0
iu=[(i,j) for i in range(k) for j in range(i,k)]
for v in it.product(vals,repeat=len(iu)):
    T=np.zeros((k,k),int)
    for (i,j),x in zip(iu,v): T[i,j]=T[j,i]=x
    if (np.sum(T*T,1)!=n).any(): continue
    if (T@T==n*np.eye(k)).all(): print(T.tolist()); found+=1; break
print('found',found)
