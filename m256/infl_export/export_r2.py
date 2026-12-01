#!/usr/bin/env python3
"""Export the Round-2 bordered GS words (8396, 19148) with the kit's own check() (in a copy)."""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
D = os.path.join(HERE, 'work', 'r2', 'mod256_round2')
os.chdir(D); sys.path.insert(0, D)
from verify_border import check
out = {}
for n, g in json.load(open('border_certificates.json')).items():
    W = check(int(n), g['desc'], g['masks'])
    out[n] = {'m': int(W.shape[1]), 'words': [''.join('+' if v == 1 else '-' for v in w) for w in W]}
json.dump(out, open(os.path.join(HERE, 'r2_words.json'), 'w'))
print({k: v['m'] for k, v in out.items()})
