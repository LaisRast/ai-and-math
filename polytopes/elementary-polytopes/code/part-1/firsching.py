"""
Reader for Firsching's classification of the 4-polytopes with at most 9 vertices [Fir20]
(https://github.com/mo271/polytope-data, classification/all4polytopes{n}vertices.txt;
fetch with ./fetch_data.sh).

Each input line:  (f0, f1, f2, f3) f03 [[x1,..,x4], ...]   (rational coordinates)

parse(line) -> (f-vector, f03, points as lists of strings "p" or "p/q")
"""
import re

LINE = re.compile(r"^\((\d+), (\d+), (\d+), (\d+)\) (\d+) (\[\[.*\]\])\s*$")
NUM = re.compile(r"-?\d+(?:/\d+)?")


def parse(line):
    line = re.sub(r"QQ\((\d+)\)", r"\1", line)      # a few lines write integers as QQ(6), -QQ(6)
    m = LINE.match(line)
    if not m:
        raise ValueError(f"bad line: {line[:80]!r}")
    f = tuple(int(m.group(k)) for k in range(1, 5))
    pts = [NUM.findall(p) for p in m.group(6)[2:-2].split("], [")]
    return f, int(m.group(5)), pts
