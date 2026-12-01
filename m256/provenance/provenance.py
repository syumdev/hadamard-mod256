#!/usr/bin/env python3
"""Provenance audit of the 1003 base orders of the M256 proof (lean, Hadamard256.universal256).

For every base order, list the external (and internal) ingredients used by (a) the Lean discharge
and (b) the computational matrix that mhcheck verified. Dates come only from repository metadata and
from citations in the files at hand (arXiv:2610.27175v2 archived in independent_audit/reports/archive,
Kumar's README in m256/classical/ingredients/kumar_d885022, Sage source docstrings, kit READMEs).
Writes provenance.csv and provenance_summary.json.
Columns: order, ingredient, source, date, used_in_lean, role, flag
  role: lean | matrix | lean+matrix
  flag: 2026-ingredient   (an input object first published in 2026 or later)
        nine-2026         (one of the nine announced orders; out of scope here)
        2026-route        (order first reached in 2026 by combining pre-2026 published results)
        2026-data-only    (classical object; only this data file was published in 2026)
        internal          (produced by the M256 kit / this project, not an external ingredient)
        none"""
import csv, json, re, collections
from pathlib import Path

H = Path(__file__).resolve().parents[2]
M = H / 'm256'; C = M / 'classical'; L = H / 'lean'
NINE = {668, 716, 892, 1132, 1244, 1388, 1676, 1772, 1916}

status = {int(r['order']): r for r in csv.DictReader(open(M / 'reports/base_orders_status.csv'))}
index = {int(r['order']): r for r in csv.DictReader(open(M / 'work/base_certificate_index.csv'))}
recipes = json.load(open(C / 'math74_recipes.json'))
res = {}
for f in ('results.jsonl', 'results_cw.jsonl'):
    for line in open(C / f):
        d = json.loads(line)
        if d['status'] == 'PASS': res[d['order']] = d

SURVEY = 'Egan et al., arXiv:2610.27175v2 (Oct 2026)'
MATH74 = ('math74 PNG archive https://www.math74.com/Hadamard/', '2026-10 (archive of ' + SURVEY + ')')
KUMAR = 'K. Kumar, github.com/vatskishan03/Hadamard @ d885022 (copy: m256/classical/ingredients/kumar_d885022)'
KIT = ('M256 kit (m256/work)', '2026-11 (kit README r1: 26 Nov 2026)')

def sage_T(t):
    if t in (47, 65, 93):
        return ('Sage T_sequences_smallcases(%d), stored set [CRSKKY1989] (passagemath 10.8.14)' % t, '1989')
    if t == 67:
        return ('Sage hadamard_matrix_cooper_wallis_smallcases db[67], Sawade 1985 (passagemath 10.8.14)', '1985')
    return ('Sage T_sequences_smallcases(%d) via Turyn/base sequences [KTR2005, BDKR2013] (passagemath 10.8.14)' % t, '<=2013')

KUMAR_T = {
    43: ('T-matrices T(43): instance from Kumar search/tmat_mult.py', '2026 (instance); T(43) existence: Seberry-Yamada 1992 Sec.3', '2026-ingredient'),
    109: ('T-matrices T(109): Kumar search ("New" in Kumar README)', '2026', '2026-ingredient'),
    151: ('T-matrices T(151): posted by Schumer, Zenodo 10.5281/zenodo.22820997', '2026-09-17', '2026-ingredient'),
    163: ('T-matrices T(163): JD-Jones-ASES/Hadamard-T v0.1.0', '2026-08-29', '2026-ingredient'),
}

# orders first settled in 2026 (arXiv:2610.27175v2 Sec. 1 and 4), excluding the nine
SETTLED_2026 = {
    1436: 'AVRH 2026-08-12', 1948: 'AVRH 2026-08-12', 1964: 'AVRH 2026-08-12',
    2076: SURVEY, 3460: SURVEY, 4844: SURVEY, 6228: SURVEY, 7612: SURVEY, 8996: SURVEY,
    3732: SURVEY, 4492: SURVEY, 5020: SURVEY, 5932: SURVEY, 5788: SURVEY, 8476: SURVEY,
    5436: 'Schumer 2026-09-17', 6644: 'Schumer 2026-09-17', 7852: 'Schumer 2026-09-17', 7172: 'Jones 2026-08-29',
    2092: 'Cooley 2026-10', 2292: 'Cooley 2026-10', 2588: 'Cooley 2026-10', 3676: 'Schumer 2026-09-17 / Cooley 2026-10',
    2284: 'Kumar 2026', 2636: 'Kumar 2026', 3964: 'Kumar 2026', 2148: 'Kumar 2026',
    3156: 'Kumar 2026 (Paley blocks)', 5260: 'Kumar 2026 (Paley blocks)', 5860: 'Kumar 2026 (Paley blocks)',
    6036: 'Kumar 2026 (Paley blocks)', 6356: 'Kumar 2026 (Paley blocks)', 6756: 'Kumar 2026 (Paley blocks)',
    7364: 'Kumar 2026 (Paley blocks)', 7660: 'Kumar 2026 (Paley blocks)', 8204: 'Kumar 2026 (Paley blocks)',
    8620: 'Kumar 2026 (Paley blocks)', 6108: 'Kumar 2026 (Miyamoto blocks)', 7532: 'Kumar 2026 (Miyamoto blocks)',
    9708: 'Kumar 2026 (Miyamoto blocks)', 9172: 'Miyamoto I from Cooley 2292 (2026-10)',
}

def math74_rows(n, role):
    """Ingredients of a math74 PNG matrix of order n, from its recorded recipe."""
    e = recipes.get(str(n), '?'); rows = []
    url = 'https://www.math74.com/Hadamard/%02d/Hadamard_%04d.png' % (n // 1000, n)
    if n in NINE:
        flag, date = 'nine-2026', '2026-08-12 (AVRH announcement)'
    elif re.search(r'TM\(103\)', e):
        flag, date = '2026-ingredient', '2026-08-29 (T(103): JD-Jones-ASES/Hadamard-T; Schneider hadamard-2060, 2026)'
    elif re.search(r'TM\(151\)', e):
        flag, date = '2026-ingredient', '2026-09-17 (T(151): Schumer)'
    elif 'SBH(86)' in e:
        flag, date = '2026-ingredient', '2026-10 (symmetric BH(86,4) -> WT(173), ' + SURVEY + ')'
    elif re.search(r'B\(\d+,\d+\)', e) and n not in (5732, 9172):
        flag, date = '2026-ingredient', '2026 (' + SETTLED_2026.get(n, 'bordered B-sequences, 2026') + ')'
    elif n in (2284, 3732):
        flag, date = '2026-ingredient', '2026 (' + SETTLED_2026[n] + ')'
    elif n in (6108, 9708):
        flag, date = '2026-ingredient', '2026 (' + SETTLED_2026[n] + '; ' + SURVEY + ' Remark 8)'
    elif n in (6036, 6356, 6756, 7660):
        flag, date = '2026-route', '2026 route (Kumar, Paley blocks x T(t)); ingredients Paley 1933, Yamada 1991, Seberry-Yamada 1990'
    else:
        flag, date = '2026-data-only', 'object pre-2026 (order not among the 2026-settled orders of ' + SURVEY + '); data file 2026-10'
    rows.append((n, 'math74 matrix %s' % e, MATH74[0] + ' ' + url, date, role, flag))
    return rows

def cw_lean(n):
    f = L / ('CW/O/O%d.lean' % n)
    s = f.read_text(); m = re.search(r'Cooper–Wallis, t = (\d+) \((.*?)\), w = (\d+) \((.*?)\)\. -/', s)
    t, ts, w, ws = int(m.group(1)), m.group(2), int(m.group(3)), m.group(4)
    rows = [(n, 'Cooper-Wallis theorem', 'Cooper-Wallis, Bull. Austral. Math. Soc. 7 (1972)', '1972', 'lean+matrix', 'none')]
    if 'Kumar' in ts:
        d = KUMAR_T[t]; rows.append((n, d[0], KUMAR, d[1], 'lean+matrix', d[2]))
    else:
        src, dt = sage_T(t); rows.append((n, 'T-sequences T(%d) (CW/T/T%d.lean)' % (t, t), src, dt, 'lean+matrix', 'none'))
    if 'turyn' in ws:
        q = re.search(r'q = (\d+)', ws).group(1)
        rows.append((n, 'Williamson-type WT(%d) from Paley conference matrix on PG(1,%s)' % (w, q), 'Turyn 1972 (built in cw.py / CW/Turyn.lean)', '1972', 'lean+matrix', 'none'))
    elif 'Kumar' in ws:
        rows.append((n, 'Williamson-type WT(47), bordered over Z_46', KUMAR + ' williamson-type/WT47.json',
                     '2026 (instance); WT(47) first listed in arXiv:2605.08661 (May 2026, survey Table 3 ref [58]); no pre-2026 source at hand', 'lean+matrix', '2026-ingredient'))
    elif 'Sage' in ws:
        rows.append((n, 'Williamson-type WT(%d)' % w, 'Sage williamson_type_quadruples_smallcases [Lon2013] (passagemath 10.8.14)', '<=2013', 'lean+matrix', 'none'))
    elif 'math74' in ws:
        mm = re.search(r'math74 PNG (\d+) \((.*?)\)\)?, block', ws)
        k = int(mm.group(1))
        for r in math74_rows(k, 'lean+matrix'):
            rows.append((n, 'WT(%d) block classes of ' % w + r[1], r[2], r[3], r[4], r[5]))
    return rows

def paley_block(n, rec, role):
    t = rec['t']; rows = [(n, 'Paley I matrix q=%s in 16 circulant blocks (s=%s) x T-matrices, Seberry-Yamada Thm 4 + GS' % (4 * rec['s'] - 1, rec['s']),
                           'Paley 1933; Yamada, Discrete Math 87 (1991); Seberry-Yamada JCMCC 7 (1990); route applied by Kumar (PALEY_BLOCKS.md)',
                           '1933/1990/1991 (route first applied 2026)', role, '2026-route')]
    if 'Kumar' in rec['T_source']:
        d = KUMAR_T[t]; rows.append((n, d[0], KUMAR, d[1], role, d[2]))
    else:
        src, dt = sage_T(t); rows.append((n, 'T-sequences T(%d)' % t, src, dt, role, 'none'))
    return rows

def miy_inputs():
    s = (L / 'Miyamoto/Instances.lean').read_text(); out = {}
    for b in re.findall(r"/-- (\d+) = 4·(\d+): Miyamoto I, recipe `([^`]*)`. -/\ntheorem mh\d+ : MHExists 256 \d+ := by\n  have hin : Paley.HadamardExists (\d+) := (.*)\n", s):
        out[int(b[0])] = (int(b[3]), re.findall(r'inp(\d+)', b[4]), re.findall(r'paley(I|II)_pp \(p := (\d+)\)', b[4]))
    return out
MIY = miy_inputs()

def lean_rows(n):
    lean = status[n]['lean']; rows = []
    if lean.startswith('Paley'):
        r = res[n]['recipe']; rows.append((n, 'Paley %s, q=%s' % (r['type'], r['q']), 'Paley, J. Math. Phys. 12 (1933)', '1933', 'lean+matrix', 'none'))
    elif lean.startswith('modular GS word'):
        rows.append((n, 'kit modular GS words (%s, round %s)' % (index[n]['construction'], index[n]['round']), KIT[0], KIT[1], 'lean+matrix', 'internal'))
        rows.append((n, 'Goethals-Seidel array (Lemma A, multigroup)', 'Goethals-Seidel 1970; kit Lemma A', '1970', 'lean+matrix', 'none'))
    elif lean.startswith('inflation'):
        rows.append((n, 'kit L3 witness words (%s, round %s)' % (index[n]['construction'], index[n]['round']), KIT[0], KIT[1], 'lean+matrix', 'internal'))
        rows.append((n, 'exact Paley I/II seeds / conference matrices (Hadamard256Infl hadI/hadII/kit*)', 'Paley 1933', '1933', 'lean+matrix', 'none'))
    elif lean.startswith('classical GS word'):
        d = res[n]
        if d['method'] == 'png': rows += math74_rows(n, 'lean+matrix')
        else: rows += paley_block(n, d['recipe'], 'lean+matrix')
    elif lean.startswith('L4'):
        d = res[n]
        if d['method'] == 'png': rows += math74_rows(n, 'lean+matrix')
        else: rows += paley_block(n, d['recipe'], 'lean+matrix')
    elif lean.startswith('Miyamoto'):
        q4, inp, pal = MIY[n]
        rows.append((n, 'Miyamoto I theorem (q=%d)' % (n // 4), 'Miyamoto, JCTA 57 (1991)', '1991', 'lean', 'none'))
        for k in inp:
            k = int(k)
            for r in math74_rows(k, 'lean'):
                fl = r[5]
                if k in NINE: fl = '2026-ingredient'   # a non-nine order resting on a nine-order matrix
                rows.append((n, 'input H(%d) from ' % q4 + r[1], r[2], r[3], 'lean', fl))
        for ty, q in pal:
            rows.append((n, 'input H(%d) from Paley %s q=%s (x Sylvester if doubled)' % (q4, ty, q), 'Paley 1933', '1933', 'lean', 'none'))
        rows += [(n, r[1], r[2], r[3], 'matrix', r[5]) for r in math74_rows(n, 'matrix')]
    elif lean.startswith('Cooper-Wallis'):
        rows += cw_lean(n)
    elif lean.startswith('dense'):
        rows += math74_rows(n, 'lean+matrix')
    return rows

rows = []
for n in sorted(status):
    rows += lean_rows(n)
    # computational matrix, when its source differs from the Lean discharge
    lean = status[n]['lean']
    if n in res and not lean.startswith(('Miyamoto', 'Cooper', 'Paley', 'classical GS', 'L4', 'dense')):
        pass
    if n in res and lean.startswith('Cooper') and res[n]['method'] == 'png':
        pass  # CW Lean matrix and the png matrix are different objects: record the png matrix too
for n in sorted(status):
    lean = status[n]['lean']
    if n in res and lean.startswith('Cooper') and res[n]['method'] == 'png':
        rows += [(n, r[1], r[2], r[3], 'matrix', r[5]) for r in math74_rows(n, 'matrix')]
rows.append(('ALL', 'couplings (32 signed-permutation / skew conference couplings, m256/reports/couplings.json)',
             'kit initial/mod256_reduction.py; skew Hadamard orders 4..196 (classical, survey Table 3: 4n for odd n<250)',
             'pre-2026 (skew Hadamard 4n, n<250 odd); data built by kit 2026-11', 'lean', 'internal'))

with open(Path(__file__).with_name('provenance.csv'), 'w', newline='') as f:
    w = csv.writer(f); w.writerow(['order', 'ingredient', 'source', 'date', 'used_in_lean', 'role', 'flag'])
    for r in rows:
        w.writerow([r[0], r[1], r[2], r[3], 'yes' if 'lean' in r[4] else 'no', r[4], r[5]])

summ = {'rows': len(rows), 'orders': len(status)}
cat = lambda r: ('Paley' if r[1].startswith('Paley ') else 'kit' if r[5] == 'internal' else
                 'math74' if 'math74' in r[2] else 'Kumar' if 'Kumar repo' in r[2] or 'vatskishan' in r[2] else
                 'Sage' if 'Sage' in r[2] else 'Turyn' if 'Turyn' in r[2] else 'theorem/other')
summ['rows_by_source'] = dict(collections.Counter(cat(r) for r in rows))
summ['lean_rows_by_source'] = dict(collections.Counter(cat(r) for r in rows if 'lean' in r[4]))
fl = collections.defaultdict(set)
for r in rows:
    if r[0] != 'ALL': fl[r[5]].add(r[0])
summ['orders_by_flag'] = {k: sorted(v) for k, v in fl.items() if k not in ('none',)}
summ['orders_by_flag_count'] = {k: len(v) for k, v in fl.items()}
lean26 = sorted({r[0] for r in rows if r[5] == '2026-ingredient' and 'lean' in r[4]})
summ['non_nine_orders_with_2026_ingredient_in_lean'] = lean26
json.dump(summ, open(Path(__file__).with_name('provenance_summary.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in summ.items() if k != 'orders_by_flag'}, indent=1))
print('2026-ingredient (lean):', lean26)
print('2026-route:', sorted(fl['2026-route']))
