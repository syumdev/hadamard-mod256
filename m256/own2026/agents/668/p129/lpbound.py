# LP relaxation proving infeasibility of developed patches on Z_129 (p=129) for n=668.
# e(u) = (T(u)-target)/256 integer, symmetric; spectrum S(chi)=base+256*e^(chi) >= 0 for chi != 1.
import numpy as np
from scipy.optimize import linprog
p=129
F=2*np.cos(2*np.pi*np.outer(np.arange(1,p),np.arange(1,65))/p)   # rows chi=1..128, cols pairs u=1..64
def lp(lo,hi,total,base,name):
    # variables e_u (64 pairs), maximize slack z: base+256*F e >= z ; sum over all u!=0 of e = 2*sum pairs = total
    n=64; c=np.zeros(n+1); c[-1]=-1
    A=np.hstack([-256*F, np.ones((128,1))]); b=np.full(128,base)
    Aeq=np.hstack([2*np.ones((1,n)),[[0]]]); beq=[total]
    r=linprog(c,A_ub=A,b_ub=b,A_eq=Aeq,b_eq=beq,bounds=[(lo,hi)]*n+[(None,None)],method="highs")
    print(f"{name}: status={r.status} max min_chi S(chi) = {-r.fun if r.status==0 else None:.3f}  (need >= 0)")
lp(-2,1,-54,412,"t=4 balanced (target 104)")
for tot in (72,74,76): lp(-2,1,tot,412,f"t=4 two near-constant words, sum e={tot}")
lp(-1,0,-52,156,"t=2 balanced (target 102)")
