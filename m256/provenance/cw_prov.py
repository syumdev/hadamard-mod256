"""Cooper-Wallis H(4 t 109) = T(t) (Sage T_sequences_smallcases) x WT(109), for t = 31, 41, 71
(orders 13516, 17876, 30956).  WT(109): Miyamoto II (Miyamoto 1991) from the symmetric Paley
conference matrix of order 54 (q = 53), the object of math74 recipe M2(C(53)); the four 109x109
matrices are those lean already uses in CW/O/O3052.lean (decoded from the math74 PNG 3052).
Built with m256/classical/cw.py; judged only by mhcheck (-m 0)."""
import hashlib, json, re, sys
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'classical'))
import cw  # noqa: E402

LEAN = HERE.parents[1] / 'lean' / 'CW' / 'O' / 'O3052.lean'
_wt = cw.wt
def wt(w, src):
    if src != 'lean3052':
        return _wt(w, src)
    s = LEAN.read_text()
    ws = re.findall(r'"([+-]*)"', re.search(r'def wStr : Array String := #\[(.*?)\]\n', s, re.S).group(1))
    W = [np.array([1 if c == '+' else -1 for c in x], dtype=np.int64).reshape(109, 109) for x in ws]
    assert np.array_equal(sum(x @ x.T for x in W), 436 * np.eye(109, dtype=np.int64))
    for i in range(4):
        for j in range(i + 1, 4):
            assert np.array_equal(W[i] @ W[j].T, W[j] @ W[i].T)
    return W, {'source': 'WT(109) Miyamoto II from C(53); data = lean CW/O/O3052.lean wStr (math74 PNG 3052)',
               'sha256_wStr': hashlib.sha256(''.join(ws).encode()).hexdigest()}
cw.wt = wt

if __name__ == '__main__':
    n = int(sys.argv[1]); out = sys.argv[2]
    t = n // (4 * 109); assert 4 * t * 109 == n
    info = cw.build(n, out, (t, 109, 'lean3052'))
    info['sha256_packed_rows'] = hashlib.sha256(open(out, 'rb').read()).hexdigest()
    print(json.dumps({k: v for k, v in info.items() if k != 'WT'} | {'WT': info['WT']}))
