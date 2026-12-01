import numpy as np, sympy as sp
from search import *
def qcat(q):
    c=np.zeros(q,dtype=np.int64)
    for x in range(1,q): c[x]=1 if pow(x,(q-1)//2,q)==1 else 2
    return c
a,b=7,439
G=Group([a,b]); ca=qcat(a); cb=qcat(b)
cat=3*ca[G.coords[:,0]]+cb[G.coords[:,1]]
found,_=search(G,cat,[188,204,236],ranks=(2,4),label='7x439')
print(found)
for (t,r),m in found.items():
    print(t,r,m,verify_words(G,[word_from_mask(cat,x) for x in m],t,r))
