#!/bin/sh
# Download M. Firsching's lists of the 4-polytopes with 5 to 9 vertices from
# https://github.com/mo271/polytope-data (directory classification/) into data/firsching/, or into
# the directory given as first argument (then set FIRSCHING_DIR to it).  The list for 9 vertices
# has about 45 MB; it is needed only for the realizations with dependent incidence equations.
set -eu
DIR=${1:-"$(dirname "$0")/data/firsching"}
BASE=https://raw.githubusercontent.com/mo271/polytope-data/main/classification
mkdir -p "$DIR"
for n in 5 6 7 8 9; do
    f=all4polytopes${n}vertices.txt
    echo "fetching $f"
    curl -fsSL --retry 3 -o "$DIR/$f" "$BASE/$f"
done
