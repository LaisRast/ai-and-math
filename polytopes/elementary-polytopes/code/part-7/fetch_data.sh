#!/bin/sh
# Download Firsching's classification of the 4-polytopes with 5..9 vertices [Fir20]
# (https://github.com/mo271/polytope-data, directory classification/; third-party data, not
# redistributed here) into data/firsching/ (or into the directory given as first argument).
# The 9-vertex file is about 45 MB (274,148 lines).
set -eu
DIR=${1:-"$(dirname "$0")/data/firsching"}
BASE=https://raw.githubusercontent.com/mo271/polytope-data/main/classification
mkdir -p "$DIR"
for n in 5 6 7 8 9; do
    f=all4polytopes${n}vertices.txt
    echo "fetching $f"
    curl -fsSL --retry 3 -o "$DIR/$f" "$BASE/$f"
done
wc -l "$DIR"/all4polytopes*vertices.txt
