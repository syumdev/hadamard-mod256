#!/usr/bin/env python3
"""Unpack preserved upstream certificate archives into reproducible paths."""
from pathlib import Path
from zipfile import ZipFile
R=Path(__file__).resolve().parent
archives=R/'archives'
items={'initial':'mod128_256_progress_certificate.zip','m128':'universal_mod128_certificate.zip','r1':'mod256_research_54_certificates.zip'}
items.update({f'r{k}':f'mod256_round{k}_certificates.zip' for k in (2,3,4,5,6,7,9,10,11,12)})
for d,f in items.items():
    out=R/d;out.mkdir(exist_ok=True)
    with ZipFile(archives/f) as z:z.extractall(out)
    print('Unpacked',f,'->',d)
