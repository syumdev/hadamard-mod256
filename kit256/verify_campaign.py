#!/usr/bin/env python3
"""Reconstruct and check all 151 explicit modular base witnesses.
Classical existence inputs and coupling certificates are separate obligations.
This is not itself a Lean proof. No reports are considered from earlier runs.
"""
import argparse,csv,hashlib,json,os,subprocess,sys,tempfile,time
from pathlib import Path
import numpy as np
R=Path(__file__).resolve().parent

def need(x,msg):
    if not bool(x):raise RuntimeError(msg)
def run(cmd,log):
    with log.open('w') as f:
        subprocess.run([str(c) for c in cmd],cwd=R,stdout=f,stderr=subprocess.STDOUT,check=True)
def read_report(path,n):
    j=json.loads(path.read_text());need(j['n']==n and j['moduli']==[256] and j['pass'] is True,'wrong verdict/order/modulus');expected=n*(n-1)//2
    for side in ('rows','columns'):
        r=j[side];need(r['pairs']==expected and r['gcd']%256==0 and r['moduli']['256']['pass'] is True and r['moduli']['256']['failing_pairs']==0,'bad side '+side)
        if 'histogram' in r:need(sum(r['histogram'].values())==expected and all(int(k)%256==0 for k in r['histogram']),'histogram mismatch')
    return j

def npy_from_packed(p,out,n):
    src=np.memmap(p,mode='r',dtype=np.uint8,shape=(n,(n+7)//8));dst=np.lib.format.open_memmap(out,mode='w+',dtype=np.int8,shape=(n,n))
    for lo in range(0,n,128):dst[lo:lo+128]=1-2*np.unpackbits(src[lo:lo+128],axis=1,count=n,bitorder='little').astype(np.int8)
    dst.flush();del dst,src

def payload(j):return {k:j[k] for k in ('n','moduli','rows','columns','pass')}
def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--orders',nargs='+',type=int);ap.add_argument('--threads',type=int,default=min(8,os.cpu_count() or 1));ap.add_argument('--original-max',type=int,default=6000,help='also run unmodified mhcheck.cpp on orders <= this value');ap.add_argument('--python-max',type=int,default=0,help='also run both uploaded Python engines for orders <= this value; slow');ap.add_argument('--reports',type=Path,required=True);ap.add_argument('--keep-packed',action='store_true');a=ap.parse_args()
    dest=a.reports.resolve();dest.mkdir(parents=True,exist_ok=False)
    allrows=list(csv.DictReader((R/'base_certificate_index.csv').open()));target={int(r['order']):r for r in allrows if r['classification']!='classical existence'};need(len(target)==151,'wrong count');orders=sorted(target) if a.orders is None else sorted(set(a.orders));need(set(orders)<=set(target),'nonmodular or unknown order')
    run(['make','-C',R/'verifier','build'],dest/'build_original.log');bin=dest/'packed_check';run(['c++','-std=c++20','-O3','-pthread',R/'verifier/packed_check.cpp','-o',bin],dest/'build_adapter.log')
    results=[]
    for n in orders:
        print('CHECK',n,flush=True);start=time.monotonic();p=dest/f'{n}.packed';log=dest/f'{n}.construct.log';j=dest/f'{n}.json';record={'order':n,'round':target[n]['round'],'certificate':target[n]['certificate_or_reference'],'status':'FAIL'}
        try:
            run([sys.executable,R/'build_witness.py',n,p],log);record['sha256_packed_rows']=digest(p)
            run([bin,n,p,a.threads,j],dest/f'{n}.check.log');ref=read_report(j,n);record['row_gcd']=ref['rows']['gcd'];record['column_gcd']=ref['columns']['gcd'];record['row_pairs']=ref['rows']['pairs'];record['column_pairs']=ref['columns']['pairs'];record['engines']=['mhcheck.cpp/packed_adapter']
            if n<=max(a.original_max,a.python_max):
                with tempfile.TemporaryDirectory() as td:
                    npy=Path(td)/f'{n}.npy';npy_from_packed(p,npy,n)
                    if n<=a.original_max:
                        q=dest/f'{n}.original.json';run([R/'verifier/build/mhcheck',npy,'-m',256,'--threads',a.threads,'--hist','--json',q],dest/f'{n}.original.log');need(payload(read_report(q,n))==payload(ref),'original disagreement');record['engines'].append('mhcheck.cpp')
                    if n<=a.python_max:
                        q=dest/f'{n}.python.json';run([sys.executable,R/'verifier/mhcheck.py',npy,'-m',256,'--engine','both','--hist','--json',q],dest/f'{n}.python.log');need(payload(read_report(q,n))==payload(ref),'Python disagreement');record['engines']+=['mhcheck.py/numpy','mhcheck.py/bigint']
            record['status']='PASS'
        except Exception as e:record['error']=str(e);print('FAIL',n,e,flush=True)
        finally:
            if not a.keep_packed and record['status']=='PASS':p.unlink(missing_ok=True)
            record['seconds']=round(time.monotonic()-start,3);results.append(record)
            with (dest/'results.jsonl').open('a') as f:f.write(json.dumps(record)+'\n')
        # Constructors can create redundant packed column files. They are never trusted.
        if record['status']=='PASS':
            folder=(R/target[n]['certificate_or_reference']).parent
            for name in (f'{n}.columns.packed',): (folder/name).unlink(missing_ok=True)
    passed={r['order'] for r in results if r['status']=='PASS'};summary={'requested':len(orders),'passed':len(passed),'failed':sorted(set(orders)-passed),'unrun_modular_bases':sorted(set(target)-set(orders)),'all_151_verified':passed==set(target),'classical_inputs_not_verified_by_this_campaign':852,'universal_lean_proof_verified':False};(dest/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2));return int(passed!=set(orders))
if __name__=='__main__':
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE') not in (None,'','0'):raise RuntimeError('Run without Python optimization: upstream constructors use assertions')
    sys.exit(main())
