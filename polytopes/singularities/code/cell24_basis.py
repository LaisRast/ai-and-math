"""Export the coordinate change produced by cell24_cone.py as 28 vectors in Q^192 (rows of
T*M), together with the labelled vertices W and facet normals B of the regular 24-cell.
The output (default data/cell24-basis.json, the file in this folder) is checked from the
definitions by cell24_check_cone.py, which uses no other program.
Usage: python3 cell24_basis.py [OUT.json]"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cell24_lib as L
import cell24_cone as C
d = L.data()
rep = L.full_representation(d)
T, W1, P = C.normal_form(d, rep, verbose=False)
U = T * d["M"]
json.dump({"W": [[str(x) for x in w] for w in d["W"]], "B": [[str(x) for x in b] for b in d["B"]], "U": [[str(x) for x in r] for r in U.rows()]}, open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'cell24-basis.json'), "w"))
print("exported", U.nrows(), "x", U.ncols())
