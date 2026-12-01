import numpy as np, sys
from scipy.optimize import milp, LinearConstraint, Bounds
p=129
F=2*np.cos(2*np.pi*np.outer(np.arange(1,p),np.arange(1,65))/p)
def run(lo,hi,total,base,name,tl):
    n=64; c=np.zeros(n+1); c[-1]=-1
    cons=[LinearConstraint(np.hstack([-256*F,np.ones((128,1))]),-np.inf,base),
          LinearConstraint(np.hstack([2*np.ones((1,n)),[[0]]]),total,total)]
    integ=np.r_[np.ones(n),0]
    r=milp(c,constraints=cons,integrality=integ,bounds=Bounds(np.r_[np.full(n,lo),-1e6],np.r_[np.full(n,hi),1e6]),
           options=dict(time_limit=tl,disp=False))
    print(name, r.status, r.message, "best", None if r.x is None else -r.fun, "dual bound", getattr(r,'mip_dual_bound',None),flush=True)
tl=float(sys.argv[1])
run(-1,0,-52,156,"t=2",tl)
run(-2,1,-54,412,"t=4 bal",tl)
for tot in (72,74,76): run(-2,1,tot,412,f"t=4 nc {tot}",tl)
