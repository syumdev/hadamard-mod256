#!/usr/bin/env python3
"""Export the GS words that build_witness.py feeds to gs_stream (one order per process)."""
import json, sys
from pathlib import Path
import numpy as np
import build_witness as bw
n = int(sys.argv[1]); out = Path(sys.argv[2]).resolve()
cap = {}
def fake_gs_stream(W, nn, o):
    cap['W'] = [np.asarray(w).astype(int).tolist() for w in W]
bw.gs_stream = fake_gs_stream
import csv
row = {int(r['order']): r for r in csv.DictReader(open('base_certificate_index.csv'))}[n]
if row['round'] == '7':
    import os
    os.chdir('r7'); sys.path.insert(0, '.')
    import verify_direct as v
    r = next(r for r in json.load(open('direct_certificates.json')) if r['N'] == n)
    N, a, b, e, f = [r[k] for k in ('N', 'a', 'b', 'e', 'f')]
    ca, ga = v.cat(a, e); cb, gb = v.cat(b, f); c = ((f + 1) * ca[:, None] + cb).ravel()
    W = np.array([1 - 2 * ((m >> c) & 1) for m in r['masks']], dtype=np.int64).reshape(4, a, b)
    t = np.arange(a * b)
    cap['W'] = [W[:, t % a, t % b].astype(int).tolist()]  # CRT: Z_ab -> Z_a x Z_b, t -> (t mod a, t mod b)
    cap['crt'] = [a, b]
else:
    bw.build(n, out.with_suffix('.unused'))
out.write_text(json.dumps({'order': n, 'round': row['round'], 'construction': row['construction'], **cap}))
print('EXPORTED', n, [len(w[0]) for w in cap['W']])
