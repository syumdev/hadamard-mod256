#!/usr/bin/env python3
"""Export the Round-6 rank-2/4 patch words (and the chain-21436 GS steps) for Lean.

Runs the kit's r6/verify.py `words` on a COPY of m256/work (infl_export/work). Output:
infl_export/r6_words.json: one record per distinct patch (a, b, masks, residue) with the 4 (or 2)
words as '+'/'-' strings indexed by i*b + j (F_27 elements encoded d0 + 3 d1 + 9 d2), and the list
of orders using it with their seed (type, q, s)."""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
R6 = os.path.join(HERE, 'work', 'r6')
os.chdir(R6); sys.path.insert(0, R6)
from verify import words
data = json.load(open('patch_candidates.json'))
chains = json.load(open('all_chain_certificates.json'))
patches = {}
def add(rec, order, seed, s, role):
    key = (rec['a'], rec['b'], tuple(rec['masks']), rec['residue'], rec['t'])
    if key not in patches:
        W, *_ = words(rec)
        patches[key] = {'a': rec['a'], 'b': rec['b'], 'masks': rec['masks'], 'residue': rec['residue'],
                        't': rec['t'], 'p': rec['p'],
                        'words': [''.join('+' if v == 1 else '-' for v in w) for w in W],
                        'uses': []}
    patches[key]['uses'].append({'order': order, 'seed': seed, 's': s, 'role': role})
for n, rec in data.items():
    add(rec, int(n), rec['seed'], rec['s'], 'r6')
ch = chains['21436']
s = ch['s']; n = s
for k, st in enumerate(ch['steps']):
    n2 = n + st['t'] * (st['p'] - 1)
    add(st, n2, ch['seed'] if k == 0 else ['chain-step', n], n, f'chain21436-step{k}')
    n = n2
out = sorted(patches.values(), key=lambda r: (r['p'], r['a']))
json.dump(out, open(os.path.join(HERE, 'r6_words.json'), 'w'))
for r in out:
    print(r['a'], r['b'], r['p'], r['t'], r['residue'], r['masks'], [u['order'] for u in r['uses']])
