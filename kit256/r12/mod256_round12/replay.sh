#!/bin/sh
set -eu
python solve.py --replay
python solve7388.py --replay
python solve5884.py --replay
c++ ${CXXFLAGS:--O3} -std=c++20 verify_packed.cpp -o verify_packed
for n in 7628 7388 5884; do
  ./verify_packed "$n" 256 "$n.rows.packed"
  ./verify_packed "$n" 256 "$n.columns.packed"
done
