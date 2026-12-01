"""Seed corner for 6108 = 2012 + 32*128: find a 32x32 corner of Paley I(2011) matching the amicable pattern
(X: M, Y2: M/2, Y0 free) with cpp/cornerdfs (seed 3), exactly as build_amicable.py does; record it."""
import sys, json, numpy as np, pathlib
OWN=pathlib.Path(__file__).resolve().parents[2]; sys.path.insert(0,str(OWN))
from build_dyadic import paley
from corner_dfs import find_c, apply
HERE=pathlib.Path(__file__).resolve().parent
am=json.load(open(HERE/'amicable_t32_x4_y11.json')); M=np.array(am['M']); N=np.array(am['N'])
typ=np.where(N!=0,'X',np.where(M!=0,'Y2','Y0'))
A_fixed=np.where(typ=='X',M,np.where(typ=='Y2',M//2,1)); free=typ=='Y0'
H=paley('I',2011)
sol=find_c(H,A_fixed,free,seed=3)
assert sol is not None, 'corner not found'
X=apply(H,sol); A=X[:32,:32]
assert np.all(A[~free]==A_fixed[~free])
json.dump(dict(order=6108,seed=['I',2011],corner=dict(rows=sol[0],cols=sol[2],rowsigns=sol[1],colsigns=sol[3])),open(HERE/'corner_6108.json','w'))
print('corner ok', sol[0][:5])
