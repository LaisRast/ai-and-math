"""
names.py -- library: the numbering C_1, ..., C_49 of the prime classes with g_2 = 2 in p7-tab-classes,
for the classes of data/28-classes.json (keys "0", ..., "49"):
sorted by (f_0 + f_3, -number of types, key).  Used by gsec_reps.py, gsec_classes.py,
gsec_census.py.  ESSENTIAL is the list of the 19 classes of p7-prop-cut-classes.

  python3 names.py

compares the sizes and the numbers of types of the classes in this order with the columns of
p7-tab-classes (typed in below).
Expected output: `mapping agrees with the table of the text (sizes and numbers of types): True`.
Exit status 1 if not.
Runtime: below 1 second.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import data_file  # noqa: E402

cl = json.load(open(data_file("28-classes.json")))
order = sorted(cl, key=lambda k: (cl[k]["level"], -cl[k]["n_types"], int(k)))
TABLE_SIZES = [2,28,182,40,216,184,292,19,640,612,124,76,50,1098,801,492,192,156,43,43,1244,1916,854,80,537,1244,537,
               1630,8605,2460,1324,26,192,1324,838,9932,9702,4902,8072,9932,34594,16960,14950,1878,34594,14950,16960,4385,4385]
TABLE_TYPES = [17,4513,17938,716,6882,3124,3058,37,3099,1878,181,105,51,820,413,161,121,93,11,4,307,138,105,33,28,17,12,
               75,56,13,11,6,4,3,2,21,6,4,3,0,6,5,4,1,0,0,0,2,0]
name = {k: i + 1 for i, k in enumerate(order)}          # json key -> number in the table
key = {v: k for k, v in name.items()}
# p7-prop-cut-classes: the classes whose members have an essential section
ESSENTIAL = [8, 11, 15, 21, 26, 29, 30, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49]
if __name__ == "__main__":
    ok = [cl[k]["size"] for k in order] == TABLE_SIZES and [cl[k]["n_types"] for k in order] == TABLE_TYPES
    if not ok:
        print([cl[k]["size"] for k in order]); print([cl[k]["n_types"] for k in order])
    print("mapping agrees with the table of the text (sizes and numbers of types):", ok)
    sys.exit(0 if ok else 1)
