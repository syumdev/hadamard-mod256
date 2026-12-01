import sys, tempfile
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'classical'))
import construct  # noqa: E402  (track C's PNG decoder: two-colour palette check, scale check)

def dense(n, path):
    with tempfile.NamedTemporaryFile(suffix='.packed') as t:
        construct.png(n, path, t.name)
        raw = np.fromfile(t.name, dtype=np.uint8).reshape(n, (n + 7) // 8)
    return 1 - 2 * np.unpackbits(raw, axis=1, count=n, bitorder='little').astype(np.int64)
