"""
Location of the data files.

  data/dependent-incidence-equations.tsv   shipped
  data/firsching/                          M. Firsching's lists all4polytopes{5..9}vertices.txt, fetched by
                                           fetch_data.sh; the environment variable FIRSCHING_DIR can name
                                           another directory
"""
import os

CODE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(CODE, "data")
FIRSCHING = os.environ.get("FIRSCHING_DIR") or os.path.join(DATA, "firsching")


def data_file(name):
    """A shipped data file, e.g. data_file("dependent-incidence-equations.tsv")."""
    return os.path.join(DATA, name)


def firsching_file(n):
    """Path of all4polytopes{n}vertices.txt; exits with a hint if it has not been fetched."""
    path = os.path.join(FIRSCHING, f"all4polytopes{n}vertices.txt")
    if not os.path.exists(path):
        raise SystemExit(f"missing {path}: run ./fetch_data.sh first (or set FIRSCHING_DIR)")
    return path
