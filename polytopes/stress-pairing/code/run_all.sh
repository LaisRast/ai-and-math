#!/bin/bash
# Run all checks in turn, on one core.  Every program prints a last line that ends with True and
# exits with status 0 if its check succeeds; the run stops at the first failure.
#   ./run_all.sh           the checks that take less than a minute each (about 3 minutes in all)
#   ./run_all.sh long      all checks (about 16 minutes)
# Needs gmpy2, numpy, the downloaded lists (./fetch_data.sh) and, for the two comparisons with
# lk_fan.py, the Python of SageMath as python3 (or PYTHON=...).
set -euo pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
export OMP_NUM_THREADS=1
run() { echo "=== $*"; $PY "$@"; }
run check_example.py
run check_example_mirror.py
run direct_examples.py
run invariance.py
run symmetric_examples.py
run polygon.py
run polygon_conewise_linear.py
run cone_sign.py
run cone_all_facets.py
run cone_examples.py
run proof_steps.py control
run census.py full 6 7 99 3600
run census.py dependent 6 9 99 3600
run operations.py removal 3600 6,7
run operations.py removal 3600 8
run operations.py sum 3600 300
run removal_lemmas.py
run count_simplicial.py
run compare_direct.py random
run compare_direct.py fan
run compare_fan.py
if [ "${1:-}" = long ]; then
    run census.py full 8 8 99 3600
    run random_polytopes.py 3600 3 537
    run proof_steps.py named
    run proof_steps.py dependent
    run proof_steps.py random 90
fi
