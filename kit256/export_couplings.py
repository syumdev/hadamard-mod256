#!/usr/bin/env python3
"""Export explicit exact couplings and identify the literature-only cases.
Optionally supply ordinary skew H_b as b.npy in --skew-dir, binary, exact Gram.
"""
import argparse,csv,json,sys
from pathlib import Path
import numpy as np
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R/'initial'))
from mod256_reduction import pair_coupling
from skew_core_reduction import paley_skew,prime

def need(x,msg):
    if not bool(x):raise ValueError(msg)

def check(P,b,d):
    need(P.shape==(b*d,b*d) and np.all(np.isin(P,[-1,0,1])),'shape/alphabet');need(np.array_equal(P.T,-P),'skew');need(np.array_equal(P@P.T,(b-1)*np.eye(b*d,dtype=np.int64)),'exact gram')
    for i in range(b):
        for j in range(b):
            A=P[i*d:(i+1)*d,j*d:(j+1)*d];need(np.all(abs(A).sum(axis=0)==int(i!=j)) and np.all(abs(A).sum(axis=1)==int(i!=j)),'block support')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True);ap.add_argument('--skew-dir',type=Path);a=ap.parse_args();data=[]
    for r in csv.DictReader((R/'induction_ledger.csv').open()):
        residue,b,d=map(int,(r['residue'],r['cores'],r['deleted']));P=None;source='published skew H; explicit witness not supplied'
        if d==2:P=pair_coupling(b);source='pair_coupling'
        elif prime(b-1):P=paley_skew(b-1);source='Paley skew conference'
        elif a.skew_dir and (a.skew_dir/f'{b}.npy').is_file():
            H=np.load(a.skew_dir/f'{b}.npy',allow_pickle=False);need(H.shape==(b,b) and np.all(np.isin(H,[-1,1])),'invalid H');H=H.astype(np.int64);I=np.eye(b,dtype=np.int64);need(np.array_equal(H@H.T,b*I) and np.array_equal(H+H.T,2*I),'H not exact skew');P=H-I;source='supplied exact skew H'
        z=dict(residue=residue,b=b,d=d,source=source,verified=False)
        if P is not None:
            P=np.asarray(P,dtype=np.int64);check(P,b,d);z.update(verified=True,P=P.tolist())
        data.append(z)
    a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(data,separators=(',',':'))+'\n');print('Explicit coupling rows:',sum(z['verified'] for z in data),'of',len(data));print('Pending:',[(z['residue'],z['b']) for z in data if not z['verified']])
if __name__=='__main__':main()
