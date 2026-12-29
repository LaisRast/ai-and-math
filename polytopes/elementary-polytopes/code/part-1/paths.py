"""
Locations of the data files and of the output directory, relative to this folder.

  data/                our own data files (shipped with the code, never overwritten)
  data/firsching/      Firsching's classification all4polytopes{5..9}vertices.txt (third party,
                       fetched by fetch_data.sh); another directory can be given by the
                       environment variable FIRSCHING_DIR
  output/              everything the scripts write
"""
import os

CODE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(CODE, "data")
OUTPUT = os.path.join(CODE, "output")
FIRSCHING = os.environ.get("FIRSCHING_DIR") or os.path.join(DATA, "firsching")


def data_file(name):
    """A shipped data file, e.g. data_file("08-count-hunt.tsv.xz")."""
    return os.path.join(DATA, name)


def firsching_file(n):
    """Path of all4polytopes{n}vertices.txt; exits with a hint if it has not been fetched."""
    path = os.path.join(FIRSCHING, f"all4polytopes{n}vertices.txt")
    if not os.path.exists(path):
        raise SystemExit(f"missing {path}: run ./fetch_data.sh first (or set FIRSCHING_DIR)")
    return path


def output_file(name):
    """A file in output/ (the directory is created if necessary)."""
    os.makedirs(OUTPUT, exist_ok=True)
    return os.path.join(OUTPUT, name)
