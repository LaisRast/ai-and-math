#!/bin/sh
# Run all programs in turn (single thread, about 4 minutes in all); the output of
# each command goes to output/log-<script>-<mode>.txt and is also shown.  Needs SageMath's
# Python as python3 (or set PYTHON=...) and Firsching's files (./fetch_data.sh or FIRSCHING_DIR).
set -eu
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
export OMP_NUM_THREADS=1
mkdir -p output
run() {
    log=output/log-$(echo "$*" | sed 's/\.py//; s/ /-/g').txt
    echo "=== $PY $*"
    $PY "$@" 2>&1 | tee "$log"
}
run d5_examples.py
run small_examples.py
run cell24.py big 4 rank
run stresses_db.py
run stresses_check.py small
run stresses_check.py hunt 1 0 100000
run stress_map_rank.py small
run stress_map_rank.py hunt 1
run stress_conditions_rank.py small
run stress_conditions_rank.py hunt 10
run hyperplane_stresses.py
run gale_seven.py compare
run census_g2.py seven
run census_check.py
