"""Search all two-distinct-prime exceptional lengths in the improved ledger."""
from mod256_reduction import ledger,exact_by_standard
from skew_core_reduction import UNKNOWN
from product_character_search import search
from pathlib import Path
import sympy as s, json
B,_=ledger(256);U={n for n in B if (n<=10000 and n in UNKNOWN) or (n>10000 and not exact_by_standard(n))}
results={}
for n in sorted(U):
 f=s.factorint(n//4)
 if len(f)!=2 or any(e!=1 for e in f.values()):continue
 p,q=map(int,f);w=search(p,q,256)
 if w is not None:
  results[n]=[p,q,list(map(int,w))]
  Path(__file__).with_name('mod256_extended_products.json').write_text(json.dumps(results,indent=2))
print('total',len(results),sorted(results),flush=True)
