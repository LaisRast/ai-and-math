#!/bin/bash
# Run the programs that take at most a few minutes each, in turn (single thread; about 15 minutes
# in all); the output of each command goes to output/log-<script>-<args>.txt and is also shown.
# Needs SageMath's Python as python3 (or set PYTHON=...) and Firsching's files (./fetch_data.sh or
# FIRSCHING_DIR).  `./run_all.sh long` also runs the long ones (about 90 minutes).
# The run stops at the first command that fails (exit status not 0), with that status; the
# last line `run_all: all commands finished` is printed only if all succeeded.
set -euo pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
export OMP_NUM_THREADS=1
mkdir -p output
run() {
    log=output/log-$(echo "$*" | sed 's/\.py//; s/[ \/]/-/g').txt
    echo "=== $PY $*"
    if $PY "$@" 2>&1 | tee "$log"; then :; else
        rc=$?
        echo "run_all: FAILED with exit status $rc: $PY $*  (log: $log)" >&2
        exit $rc
    fi
}
# no data needed
run primes_gyrobifastigium.py
run gyrobifastigium_class.py
run primes_polygon_family.py check
run primes_polygon_family.py find 7
run polygon_family_replay.py
run primes_path.py 4
run primes_path.py 5
run primes_path.py 6
# first implementation (Sage)
run removal_moves.py validate 200
run primes_flip_graph_small.py
run primes_obstructed_table.py
run primes_random_pool.py replay
# second implementation
run census_incidences.py 1
run census_incidences.py 2
run census_incidences.py 0
rm -f output/state_g1.pkl output/state_g2.pkl
run census_classes.py 1
run census_classes.py 2
run classes_analysis.py
run classes_tables.py
xz -dc data/28-types.tsv.xz | cmp output/types.tsv -
cmp output/tables.md data/28-tables.md
echo "types.tsv and tables.md as in data/"
run classes_facts.py
run linear_invariants.py 1000
run validate_unit.py 10
# independent code
run independent_load.py
run independent_four.py
run independent_reduce.py split
run independent_reduce.py move
run independent_reduce.py any 1
run independent_reduce.py any 2
run independent_reduce.py any 3
run independent_check_g2_2.py
# cuts by a tetrahedron, and the flip graph of C_8
run names.py
run gsec.py
run gsec_reps.py
run gsec_classes.py 2000 600
run gsec_census.py 600
run independent_sections.py
run independent_cut_c8.py
# the corank c under a cut (Sage)
run cut_corank.py
run figure_flipgraph.py
run larger_sample.py 40
run peelable_classes.py
if [ "${1:-}" = long ]; then
    run primes_decompose.py census 1
    run validate_e2e.py 560
    run random_order.py 2 6000 3 330 1
    run random_order.py 1 0 2 200 1
    rm -f output/allout_g1.pkl output/allout_g2.pkl output/allout_memo.pkl
    run all_outcomes.py 1 3600 23
    run all_outcomes.py 2 7200 23
    run independent_census_checks.py
fi
echo "run_all: all commands finished"
