#!/bin/bash
# usage: check_one.sh NAME ORDER  (spec in specs/NAME.json) ; builds, runs both engines at -m 256, removes matrix
set -u
cd "$(dirname "$0")"
n=$1; N=$2
sha=$(python3 build_infl.py specs/$n.json mats/$n.packed) || { echo "BUILD FAIL $n"; exit 1; }
echo "$sha" > reports/$n.sha256
../../verifier/build/mhcheck mats/$n.packed --packed $N -m 256 --threads 4 --json reports/$n.cpp.json > reports/$n.cpp.log 2>&1; ec1=$?
python3 ../../verifier/mhcheck.py mats/$n.packed --packed $N -m 256 --engine numpy --json reports/$n.numpy.json > reports/$n.numpy.log 2>&1; ec2=$?
sha2=$(shasum -a 256 mats/$n.packed | cut -d' ' -f1)
echo "$n N=$N sha=$sha recheck=$sha2 cpp_exit=$ec1 numpy_exit=$ec2"
rm -f mats/$n.packed
