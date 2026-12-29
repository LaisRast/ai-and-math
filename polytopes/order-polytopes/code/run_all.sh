#!/bin/sh
# Runs all checks one after the other (about 4 minutes on one core of a laptop).
# The output of each command goes to output/, generated data (posets, certificates) to data/.
# The order matters: enumerate_posets.py writes the list of posets, census.py the certificates that
# unique_slack.py and subdivide.py read, and "subdivide.py status" the tables that "compare" reads.
# Needs a python3 that can import the module sage; another interpreter can be named with PYTHON=...
set -eu
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
mkdir -p output data
run() {
    log=output/$(echo "$*" | sed 's/\.py//; s/\//-/g; s/ /-/g').txt
    echo "=== $*"
    $PY -W ignore "$@" > "$log" 2>&1 || { cat "$log"; exit 1; }
    cat "$log"
}
# Proposition 8.1
run enumerate_posets.py 7
for n in 3 4 5 6; do run census.py $n; done
for r in "0 200" "200 500" "500 800" "800 1050" "1050 1300" "1300 1700" "1700 2045"; do
    # shellcheck disable=SC2086
    run census.py 7 $r
done
run certificate_2_3_2.py
run unique_slack.py census 6
run unique_slack.py census 7
# Parts (i) and (ii) of Proposition 8.1 with the second program
run independent/census.py 6
run independent/gale_cert.py 5
run independent/ctrl.py
run independent/gb_generic.py
# Section 7: subdividing edges
run subdivide.py example
for n in 1 2 3 4 5 6 7; do run subdivide.py status $n; done
run subdivide.py compare
# Table 1
run order_table.py exact
# Graphic order polytopes of cycle posets (Introduction)
run graphic.py control
run graphic.py cycles 8
