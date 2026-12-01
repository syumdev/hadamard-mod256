#!/bin/bash
cd "$(dirname "$0")"; n=$1
python3 cw_prov.py $n mats/cw$n.packed > reports/cw$n.build.json || { echo "BUILD FAIL"; exit 1; }
../../verifier/build/mhcheck mats/cw$n.packed --packed $n -m 0 --threads 4 --json reports/cw$n.cpp.json > reports/cw$n.cpp.log 2>&1; e1=$?
python3 ../../verifier/mhcheck.py mats/cw$n.packed --packed $n -m 0 --engine numpy --json reports/cw$n.numpy.json > reports/cw$n.numpy.log 2>&1; e2=$?
echo "cw$n sha=$(shasum -a 256 mats/cw$n.packed | cut -d' ' -f1) cpp_exit=$e1 numpy_exit=$e2"
rm -f mats/cw$n.packed
