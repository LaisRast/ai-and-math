"""
Downloads the list of all combinatorial types of 4-polytopes with 5-9 vertices by M. Firsching
[Fir20] from its public source into firsching-list/ (45 MB), and compares the file for 9
vertices with the SHA-256 value of the copy that was used for the computations in the text.

Usage: python3 download_list.py          all files (n = 5, ..., 9)
       python3 download_list.py 5 6 7 8  only the small ones (0.2 MB)
"""
import hashlib
import os
import sys
import urllib.request

URL = "https://raw.githubusercontent.com/mo271/polytope-data/main/classification/"
SHA9 = "950532a329ca7f75565996c30f64268ecc83e16e5d2fa386c897a9bac3d43af9"
DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "firsching-list")

if __name__ == "__main__":
    DIR = os.environ.get("FIRSCHING_DIR", DIR)
    os.makedirs(DIR, exist_ok=True)
    for n in [int(x) for x in sys.argv[1:]] or [5, 6, 7, 8, 9]:
        name = f"all4polytopes{n}vertices.txt"
        with urllib.request.urlopen(URL + name) as r:
            data = r.read()
        with open(os.path.join(DIR, name), "wb") as fh:
            fh.write(data)
        print(name, len(data), "bytes,", data.count(b"\n"), "lines")
        if n == 9:
            print("  same file as used for the text:", hashlib.sha256(data).hexdigest() == SHA9)
