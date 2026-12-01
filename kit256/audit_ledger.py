#!/usr/bin/env python3
"""Rebuild the universal M256 base ledger, with certificate pointers.
Classical existence facts (survey Tables 3-5) are external theorem inputs.
This checks set coverage, parameters and the exact two-coordinate couplings;
it does not independently prove each external existence theorem or replay all matrix constructors.
Run with ordinary Python, not -O.
"""
import csv, json, sys
from pathlib import Path
import numpy as np
import sympy as sp
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'initial'))
from mod256_reduction import ledger, pair_coupling, exact_by_standard
from skew_core_reduction import UNKNOWN, character_witness, paley_skew

def require(v,msg):
    if not v: raise RuntimeError(msg)
def read(path):return json.loads((ROOT/path).read_text())
M=256
B, rows=ledger(M)
require(len(rows)==32 and len(B)==1003 and max(B)==45804,'base set')
require({x[0] for x in rows}==set(range(4,256,8)),'residue classes')
with (ROOT/'induction_ledger.csv').open('w',newline='') as f:
    out=csv.writer(f);out.writerow(['residue','cores','deleted','threshold','base_count','coupling'])
    for a,b,d,T,h in rows:
        require(T==b*(a-d)==a+M*h and 1<=h<=b,'induction equation')
        require(a not in UNKNOWN and a+M not in UNKNOWN and a+M<=508,'exact seeds')
        require(all((b-j)*(a-d)+j*(a+M-d)==T+j*M for j in range(h)),'starting interval')
        if d==2:
            P=pair_coupling(b)
            require(P is not None and P.shape==(b*d,b*d),'P existence')
            require(np.array_equal(P.T,-P) and np.array_equal(P@P.T,(b-1)*np.eye(b*d,dtype=np.int64)),'P Gram')
            for i in range(b):
                for j in range(b):
                    A=P[i*d:(i+1)*d,j*d:(j+1)*d]
                    require(np.all(np.abs(A).sum(axis=0)==int(i!=j)) and np.all(np.abs(A).sum(axis=1)==int(i!=j)),'P blocks')
            src='explicit signed-permutation coupling (initial/mod256_reduction.py)'
        else:
            require(b%4==0 and 4<=b<356,'skew existence range')
            if sp.isprime(b-1):
                P=paley_skew(b-1);src='explicit Paley skew conference'
            else:src='skew Hadamard existence: survey Table 3'
        out.writerow([a,b,d,T,h,src])
initial={n:('initial/mod256_final_audit.py','quadratic-character quadruple') for n in B if ((n<=10000 and n in UNKNOWN) or (n>10000 and not exact_by_standard(n))) and character_witness(n,M)}
for n in map(int,read('initial/mod256_extended_products.json')):
    require(n in B,'initial product order outside base ledger')
    require(n not in initial,'duplicate initial certificate')
    initial[n]=('initial/mod256_extended_products.json','product-character quadruple')
require(len(initial)==24,'initial 24 witnesses')
# Select actual successful certificate records, not exploratory candidate lists.
# The rank-2/4 round-6 file has 32 records, each replayed by verify.py.
rounds=[]
def add(roundnum,path,mode='keys',kind=''):
    j=read(path)
    if mode=='keys': ns={int(k) for k in j}
    elif mode=='order': ns={int(r['order']) for r in j}
    elif mode=='N': ns={int(r['N']) for r in j}
    elif mode=='one': ns={int(j['N'])}
    else: raise RuntimeError(mode)
    rounds.append((roundnum,ns,path,kind))
add(1,'r1/mod256_research/certificates.json',kind='multigroup GS')
add(2,'r2/mod256_round2/border_certificates.json',kind='bordered GS')
add(3,'r3/mod256_round3/product_certificates.json',kind='quaternion product + GS')
add(4,'r4/new_certificates.json','order','character quadruple + GS')
add(5,'r5/mod256_round5/new_certificates.json','order','character quadruple + GS')
add(6,'r6/patch_candidates.json',kind='rank-2/4 inflation')
add(6,'r6/dyadic_verified.json',kind='dyadic rank-8 inflation')
add(6,'r6/all_chain_certificates.json',kind='iterated inflation')
add(7,'r7/direct_certificates.json','N','product-character quadruple + GS')
add(7,'r7/oct_verified.json',kind='octonion inflation')
add(9,'r9/weighted_certificates.json',kind='conference inflation')
add(10,'r10/weighted_certificates.json',kind='conference inflation')
add(10,'r10/direct_20428.json','one','weighted arbitrary-corner inflation')
add(11,'r11/mod256_round11/certificates_236.json',kind='complex inflation')
for n in (5884,7388,7628):
    path=f'r12/mod256_round12/{n}.json'
    require((ROOT/path).is_file(),'final witness absent')
    rounds.append((12,{n},path,'lexicographic / amicable inflation'))
covered={}; counts={}
for r,ns,path,kind in rounds:
    require(not (ns & covered.keys()),f'duplicate count in {path}')
    for n in ns:covered[n]=(path,kind,r)
    counts[r]=counts.get(r,0)+len(ns)
E=set(read('initial/mod256_remaining_orders.json'))
require(len(E)==127 and set(covered)==E,'round certificates do not equal original 127 exceptions')
require(not set(initial)&E,'initial/later overlap')
classical={}
for n in B-set(initial)-E:
    if n<=10000:
        require(n not in UNKNOWN,f'uncovered ordinary order {n}')
        classical[n]='Survey Table 5 complement (ordinary H)'
    else:
        c=exact_by_standard(n);require(c is not None,f'no standard theorem at {n}');classical[n]=c+' (Survey Tables 3-4)'
require(len(classical)==852,'classical count')
with (ROOT/'base_certificate_index.csv').open('w',newline='') as f:
    out=csv.writer(f);out.writerow(['order','residue','classification','construction','certificate_or_reference','round'])
    for n in sorted(B):
        if n in classical:out.writerow([n,n%M,'classical existence',classical[n],'Egan et al. arXiv:2610.27175v2',''])
        elif n in initial:out.writerow([n,n%M,'initial modular',initial[n][1],initial[n][0],0])
        else:out.writerow([n,n%M,'later modular',covered[n][1],covered[n][0],covered[n][2]])
with (ROOT/'exception_certificate_index.csv').open('w',newline='') as f:
    out=csv.writer(f);out.writerow(['order','round','construction','certificate'])
    for n in sorted(E):out.writerow([n,covered[n][2],covered[n][1],covered[n][0]])
print('PASS: 32 residue classes, 1003 distinct finite bases, max 45804')
print('PASS: 852 classical + 24 initial modular + 127 later modular = 1003')
print('PASS: later certificate records cover the original 127 exceptions exactly; no literature-only replacement counted')
print('Round counts:',counts)
print('Classical input counts:',{k:sum(x==k for x in classical.values()) for k in sorted(set(classical.values()))})
print('Uncovered base orders:',sorted(B-set(classical)-set(initial)-E))
print('No reliance on M128 or the Golay-family reduction in this version.')
