"""
Access to the list of all combinatorial types of 4-polytopes with 5-9 vertices by M. Firsching
[Fir20] (https://github.com/mo271/polytope-data, folder classification/), one type per line:

    (f0, f1, f2, f3) f03 [[x1, x2, x3, x4], ...]        (rational coordinates)

The list is not part of this folder.  `python3 download_list.py` puts it into firsching-list/;
the environment variable FIRSCHING_DIR can name another folder.  The label n/line of a type is
the number of vertices and the line number, counted from 1, in the file for n vertices.
"""
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
DIR = os.environ.get("FIRSCHING_DIR", os.path.join(HERE, "firsching-list"))
ORDERS = os.path.join(HERE, "data", "vertex-orders.tsv")

LINE = re.compile(r"^\((\d+), (\d+), (\d+), (\d+)\) (\d+) (\[\[.*\]\])\s*$")
NUM = re.compile(r"-?\d+(?:/\d+)?")
_lines = {}


def path(n):
    p = os.path.join(DIR, f"all4polytopes{n}vertices.txt")
    if not os.path.exists(p):
        raise SystemExit(f"missing {p}\nrun  python3 download_list.py  first")
    return p


def parse(line):
    """(f-vector, f03, list of points as lists of strings 'a' or 'a/b')."""
    line = re.sub(r"QQ\((\d+)\)", r"\1", line)      # a few lines write integers as QQ(6), -QQ(6)
    m = LINE.match(line)
    if not m:
        raise ValueError(f"bad line: {line[:80]!r}")
    f = tuple(int(m.group(k)) for k in range(1, 5))
    pts = [NUM.findall(p) for p in m.group(6)[2:-2].split("], [")]
    return f, int(m.group(5)), pts


def realization(label):
    """parse(...) of the type with the label n/line."""
    n, line = map(int, label.split("/"))
    if n not in _lines:
        _lines[n] = open(path(n)).read().split("\n")
    return parse(_lines[n][line - 1])


def orders(fn=ORDERS):
    """Rows (label, side, NG, order) of data/vertex-orders.tsv.  The order is a list of indices:
    for side 'primal' into the points of the list, for side 'dual' into the lexicographically
    sorted vertices of the polar { y : y.(x - c) <= 1 for all x in P }, c = mean of the
    vertices of P."""
    out = []
    for row in open(fn).read().splitlines()[1:]:
        label, side, ng, order = row.split("\t")
        out.append((label, side, int(ng), [int(k) for k in order.split()]))
    return out
