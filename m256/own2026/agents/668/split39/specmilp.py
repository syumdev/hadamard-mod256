"""Spectral necessary condition for a group block G (abelian, Z_n1 x Z_n2) in multigroup GS mod 256.
corr(u) = tau + 256 e(u) (u != 0), e integer in [lo,hi]; S(chi) = 4m - tau + 256 Re e^(chi) >= 0 for chi != 1;
sum_{u!=0} e(u) = E.  Reports max over e of min_chi S(chi) (negative => impossible)."""
import sys, numpy as np, itertools as it
from scipy.optimize import milp, LinearConstraint, Bounds
n1,n2=int(sys.argv[1]),int(sys.argv[2]); m=n1*n2; tau=int(sys.argv[3]); Es=[int(x) for x in sys.argv[4].split(',')]
tl=float(sys.argv[5]) if len(sys.argv)>5 else 120
G=[(a,b) for a in range(n1) for b in range(n2)]
cls=[];seen=set()
for g in G:
    if g==(0,0) or g in seen: continue
    o={g,((-g[0])%n1,(-g[1])%n2)}; seen|=o; cls.append(sorted(o))
lo=-((512+tau)//256) if True else -2
lo=int(np.ceil((-4*m-tau)/256)); hi=int(np.floor((4*m-tau)/256))
chars=[(k1,k2) for k1 in range(n1) for k2 in range(n2) if (k1,k2)!=(0,0)]
F=np.array([[sum(np.cos(2*np.pi*(k1*a/n1+k2*b/n2)) for (a,b) in o) for o in cls] for (k1,k2) in chars])
cnt=np.array([len(o) for o in cls])
for E in Es:
    n=len(cls); c=np.zeros(n+1); c[-1]=-1
    cons=[LinearConstraint(np.hstack([-256*F,np.ones((len(chars),1))]),-np.inf,4*m-tau),
          LinearConstraint(np.r_[cnt,0][None,:],E,E)]
    r=milp(c,constraints=cons,integrality=np.r_[np.ones(n),0],
           bounds=Bounds(np.r_[np.full(n,lo),-1e7],np.r_[np.full(n,hi),1e7]),options=dict(time_limit=tl))
    print(f"G=Z{n1}xZ{n2} tau={tau} E={E}: status={r.status} best={None if r.x is None else round(-r.fun,2)} bound={getattr(r,'mip_dual_bound',None)}",flush=True)
