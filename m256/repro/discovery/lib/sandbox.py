"""Mechanical input isolation for discovery processes.

install(out_dir) adds a CPython audit hook (PEP 578) that inspects every `open` event
(builtins.open, io.open, os.open, np.load/np.save through them) and every
`subprocess.Popen` event.  A read is allowed only for

  * the Python installation (sys.prefix / sys.base_prefix / site-packages), the
    interpreter's own code objects, and /dev/null, /dev/urandom;
  * source code under m256/repro/discovery/lib/ and m256/repro/discovery/archived/
    (*.py, *.cpp only), and compiled helpers under discovery/bin/;
  * the per-run output directory (write and read back).

Everything else raises PermissionError *before* the file is opened.  In particular
every path below kit256/, m256/work/, addendum256/, m256/witnesses/, m256/reports/,
m256/repro/historical/ and any *.json / *.log / *.txt / *.npy / *.npz / *.packed /
*.gz outside the run directory is refused.  Each allowed and refused open is appended
to <out_dir>/opens.log so that test_isolation.py can audit the run afterwards.

Python audit hooks cannot be removed once installed, so this also covers code that
the discovery program imports later.
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[4]          # .../hadamard
DISC = Path(__file__).resolve().parents[1]          # .../m256/repro/discovery
FORBIDDEN_ROOTS = [REPO / "kit256", REPO / "m256" / "work", REPO / "addendum256",
                   REPO / "m256" / "witnesses", REPO / "m256" / "reports",
                   REPO / "m256" / "repro" / "historical", REPO / "m256" / "repro" / "demo_run1",
                   REPO / "kit", REPO / "m256" / "infl_export", REPO / "m256" / "classical"]
CODE_ROOTS = [DISC / "lib", DISC / "archived", DISC / "bin"]
DATA_SUFFIX = {".json", ".jsonl", ".log", ".txt", ".npy", ".npz", ".packed", ".gz", ".csv", ".zip"}
SYS_ROOTS = sorted({Path(p).resolve() for p in (sys.prefix, sys.base_prefix, sys.exec_prefix)
                    if p} | {Path(p).resolve() for p in sys.path if p and "site-packages" in p})

_log = None
_out = None


def _real(path) -> Path | None:
    if isinstance(path, int):
        return None
    if isinstance(path, bytes):
        path = os.fsdecode(path)
    try:
        return Path(os.path.realpath(os.fspath(path)))
    except Exception:
        return None


def _under(p: Path, roots) -> bool:
    for r in roots:
        try:
            p.relative_to(r)
            return True
        except ValueError:
            pass
    return False


def verdict(p: Path) -> str:
    """Return '' if allowed, else the reason for refusal."""
    if _out is not None and _under(p, [_out]):
        return ""
    if _under(p, [r.resolve() for r in FORBIDDEN_ROOTS]):
        return "forbidden root"
    if _under(p, CODE_ROOTS):
        if p.suffix in (".py", ".cpp", ".pyc", "") or "__pycache__" in p.parts:
            return ""
        return "non-code file under discovery code dir"
    if str(p) in ("/dev/null", "/dev/urandom", "/dev/random"):
        return ""
    if p.suffix.lower() in DATA_SUFFIX:
        return "data file outside run dir"
    if _under(p, SYS_ROOTS):
        return ""
    if p.parts[:2] in (("/", "System"), ("/", "usr"), ("/", "Library"), ("/", "opt"), ("/", "private")) \
            and not _under(p, [REPO]):
        return ""  # dyld / locale / tmp machinery, never repository data
    return "path outside allowlist"


def _hook(event, args):
    if event == "open":
        p = _real(args[0])
        if p is None:
            return
        why = verdict(p)
        if _log is not None:
            _log.write(f"{'DENY' if why else 'ok  '}\t{p}\t{why}\n")
            _log.flush()
        if why:
            raise PermissionError(f"discovery sandbox: refusing to open {p} ({why})")
    elif event == "subprocess.Popen" and _log is not None:
        _log.write(f"exec\t{args[0]}\t{args[1]!r}\n")
        _log.flush()


def install(out_dir) -> None:
    global _log, _out
    _out = Path(out_dir).resolve()
    _out.mkdir(parents=True, exist_ok=True)
    _log = open(_out / "opens.log", "a", buffering=1)  # opened before the hook exists
    sys.addaudithook(_hook)
    if not __debug__:
        raise RuntimeError("run without python -O")


def _recon_hook_factory(out: Path, allow):
    allow = {Path(a).resolve() for a in allow}
    code_roots = [r.resolve() for r in (REPO / "kit256", REPO / "m256" / "work", REPO / "addendum256")]

    def hook(event, args):
        if event != "open":
            return
        p = _real(args[0])
        if p is None:
            return
        why = ""
        if p in allow or _under(p, [out]):
            why = ""
        elif _under(p, code_roots):
            if not (p.suffix in (".py", ".pyc") or "__pycache__" in p.parts):
                why = "archive data file (reconstruction may import code only)"
        elif _under(p, [r.resolve() for r in FORBIDDEN_ROOTS]):
            why = "forbidden root"
        elif p.suffix.lower() in DATA_SUFFIX and not _under(p, SYS_ROOTS):
            why = "data file outside run dir"
        if _log is not None:
            _log.write(f"{'DENY' if why else 'ok  '}\t{p}\t{why}\n")
        if why:
            raise PermissionError(f"reconstruction sandbox: refusing to open {p} ({why})")
    return hook


def install_recon(out_dir, allow=()) -> None:
    """Reconstruction stage: may import archived *code* (.py) but no archived data."""
    global _log, _out
    _out = Path(out_dir).resolve()
    _out.mkdir(parents=True, exist_ok=True)
    _log = open(_out / "recon_opens.log", "a", buffering=1)
    sys.addaudithook(_recon_hook_factory(_out, allow))
