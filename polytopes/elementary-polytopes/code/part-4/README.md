# Programs for Part IV

No theorem of Part IV rests on a computation, apart from the four colour theorem. The programs check the counterexample from its coordinates and test the other statements on examples. A program stops with an error if a statement is wrong for one of its examples.

## Requirements

Python 3.9 or newer, standard library only. `bending.py` also needs `numpy`. All programs are single-threaded. Arithmetic is exact, except in `bending.py`. The random programs take the running time in seconds as an argument and an optional seed; the numbers of examples depend on the computer.

## Which program checks which statement

| Program | Statements (labels in the text) | Result | Time |
|---|---|---|---|
| `counterexample.py` | the counterexample to Kalai's colouring conjecture: `p4-lem-example`, `p4-thm-counterexample`, `p4-comp-example`, the tables `p4-tab-facets` and `p4-tab-two-faces` entry by entry; the pyramids in `p4-thm-counterexample-all` for d = 5, 6, 7 | all confirmed | 1 s |
| `counterexample_second.py` | the same without the tables, with independent code | all confirmed | 3 s |
| `small_polytopes.py DIRECTORY` | `p4-comp-small`: triangulations of the 2-faces of all elementary 4-polytopes with at most 9 vertices | 6213 types, 19098 triangulations, all 5-colourable | 30 s |
| `structure.py d seconds [seed]`, d = 4, 5, 6 | `p4-prop-separators`, `p4-prop-cut`, `p4-prop-additive`, `p4-thm-gluing` (1), `p4-lem-sections-of-pieces`, `p4-lem-crossing`, `p4-thm-cliques`, `p4-thm-classification`, `p4-cor-polar`, `p4-conj-extend`, `p4-thm-facets`, `p4-thm-exceptional`, `p4-thm-face-relations`, `p4-thm-four` | `p4-comp-classification` | 20 s for each d |
| `gluing.py d seconds [seed]`, d = 3, ..., 6 | the construction in the proof of `p4-thm-gluing` (2), with rational coordinates | `p4-comp-steps` | 12 s for each d |
| `bending.py d seconds [seed]`, d = 4, 5 | `p4-thm-incidence`, `p4-prop-bending`, `p4-prop-bending-elementary`, floating point | `p4-comp-steps` | 20 s for each d |
| `uniqueness.py d seconds [seed]`, d = 3, 4, 5 | `p4-thm-unique`, `p4-thm-two-sided`, all orders of the cuts | `p4-comp-uniqueness` | 15 s for each d |
| `operations.py` | products, wedges, cubes, the exchange for hypersimplices, prisms, self-dual polytopes, toric g-polynomials, pairs (f_0, f_{d-1}), f-vectors, steps of 3-polytopes, examples | `p4-comp-operations` | 5 s |

`polytope.py` (polytopes as vertex-facet incidences: faces, sections, cuts, gluings, polars, isomorphism, exact hulls) and `random_elementary.py` (random elementary polytopes) are used by the other programs.

The numbers in the text come from the commands

    python3 structure.py 4 20 2
    python3 structure.py 5 20 2
    python3 structure.py 6 20 1
    python3 bending.py 4 20        (and 5 20)
    python3 uniqueness.py 3 15     (and 4 15, 5 15)

## Data

`small_polytopes.py` needs the classification of the 4-polytopes with at most 9 vertices by M. Firsching [Fir20], <https://github.com/mo271/polytope-data>. It is not included. `../part-1/fetch_data.sh DIRECTORY` downloads it (about 45 MB).
