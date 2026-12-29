#!/bin/sh
# Runs every check of the text in turn (one core, one to three minutes in all).
# Needs SageMath's Python as python3; with older versions of Sage also: PYTHON="sage -python" ./run_all.sh
set -eu
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
run() { echo "== $*"; $PY "$@"; }
run hand_checks.py
run cone_checks.py prime 6
run cone_checks.py prime 7
run cone_checks.py prime 8
run cone_checks.py hs 8 0
run cone_checks.py hs 9 0
run independent_checks.py quad 6
run independent_checks.py quad 7
run independent_checks.py quad 8
run pfaffian6.py
for nk in "6 3" "7 3" "8 3" "8 4" "9 3" "9 4" "10 3" "10 4" "10 5" "11 4"; do
    # shellcheck disable=SC2086
    run family.py $nk
done
run independent_checks.py tan 6 3
run independent_checks.py tan 7 3
run stresses_table.py
