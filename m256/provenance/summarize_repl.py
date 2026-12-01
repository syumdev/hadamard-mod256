"""Collect the mhcheck results of the replacement matrices into replacements.json."""
import json
from pathlib import Path
H = Path(__file__).resolve().parent
rows = {}
def eng(prefix):
    out = {}
    for e in ('cpp', 'numpy'):
        f = H / 'reports' / f'{prefix}.{e}.json'
        if not f.exists(): out[e] = None; continue
        d = json.load(open(f))
        out[e] = {'pass': d['pass'], 'moduli': d['moduli'], 'rows_pairs': d['rows']['pairs'], 'rows_gcd': d['rows']['gcd'],
                  'cols_pairs': d['columns']['pairs'], 'cols_gcd': d['columns']['gcd']}
    return out
def sha(prefix):
    for line in (H / 'reports').glob(f'run_{prefix}.out'):
        t = line.read_text().split()
        for x in t:
            if x.startswith('sha='): return x[4:]
repl = json.load(open(H / 'replaced.json')); alt = json.load(open(H / 'alt.json'))
for n, f in repl.items():
    sp = json.load(open(H / 'specs' / f))
    if sp.get('route') == 'cw':
        rows[n] = {'route': '(a) Cooper-Wallis', 'lean': f'Hadamard256.Prov.mh{n}', 'detail': sp['source'],
                   'modulus': 0, 'sha256_packed_rows': sha('cw' + n), 'mhcheck': eng('cw' + n)}
    else:
        rows[n] = {'route': '(b) rank-%d inflation' % sp['t'], 'lean': f'Hadamard256.Prov.mh{n}',
                   'detail': f"N = {sp['s']} + {sp['t']}({sp['a']*sp['b']}-1); G = Z_{sp['a']} x Z_{sp['b']}, residue {sp['residue']}; "
                             f"seed Paley {sp['seed_type']} q={sp['q']}; words: {sp['word_source']}",
                   'modulus': 256, 'sha256_packed_rows': sha(n), 'mhcheck': eng(n)}
for n, f in alt.items():
    sp = json.load(open(H / 'specs' / f))
    rows[n + '_infl'] = {'route': '(b) rank-%d inflation (alternative, not used by universal256_no2026T)' % sp['t'],
                         'lean': f'Hadamard256.Prov.mh{n}_infl',
                         'detail': f"N = {sp['s']} + {sp['t']}({sp['a']*sp['b']}-1); G = Z_{sp['a']} x Z_{sp['b']}, residue {sp['residue']}; "
                                   f"seed Paley {sp['seed_type']} q={sp['q']}; words: {sp['word_source']}",
                         'modulus': 256, 'sha256_packed_rows': sha(n), 'mhcheck': eng(n)}
for k, v in rows.items():
    m = v['mhcheck']; ok = all(m[e] and m[e]['pass'] for e in ('cpp', 'numpy'))
    if ok: ok = m['cpp']['rows_gcd'] == m['numpy']['rows_gcd'] and m['cpp']['cols_gcd'] == m['numpy']['cols_gcd']
    v['both_engines_pass_and_agree'] = ok
json.dump(rows, open(H / 'replacements.json', 'w'), indent=1)
for k, v in sorted(rows.items()):
    print(k, v['route'], v['both_engines_pass_and_agree'], v['sha256_packed_rows'], v['mhcheck']['cpp']['rows_pairs'] if v['mhcheck']['cpp'] else None, v['mhcheck']['cpp']['rows_gcd'] if v['mhcheck']['cpp'] else None)
