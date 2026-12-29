# Programs for Part II

No proof of a theorem of Part II uses a computer. The programs test the statements, check examples and make the searches of Section "Counting, and simple vertices or tetrahedral facets". Only the results of these searches ("Computation" in the text) and the numbers for the census rest on programs.

All programs use plain Python 3.10 or newer, nothing else; `search_cells.py` also needs a C compiler (`cc`). They compute with integers and fractions only. Every program is single-threaded and starts with a docstring that says what it checks and how to run it. A program stops with an error if a statement fails. The times are from one core of a laptop.

## Which program checks which statement

| Statement (label in the source) | Command | Result | Time |
|---|---|---|---|
| census (`p2-sec-data`) | `census.py --download` | 1, 3, 16, 240, 5953 elementary types with 5, ..., 9 vertices | 1 min |
| `p2-comp-char`, `p2-comp-census-sections`, `p2-comp-defect`, `p2-comp-moves-before`; the census in `p2-comp-decomposition` and `p2-comp-consequences` | `check_census.py [i k]` | no violation; the numbers in the text (with `i k` the random cuts differ, so the numbers of pieces in `p2-comp-decomposition` can differ by a few) | 4 min |
| `p2-comp-irreducible`; rooted steps in `p2-comp-consequences` | `check_pyramids.py` | no violation; seven section-irreducible bases; 2064 + 87 pairs | 3 s |
| `p2-comp-gluing` | `glue_coordinates.py` | 562 gluings agree with the formal gluing; 21 lose a vertex; 17 are impossible | 12 s |
| `p2-comp-decomposition` | `check_gluings.py blocks`, `check_gluings.py edges` | only simplices, pyramids and hypersimplices; edge condition correct | 20 s |
| `p2-comp-bending` | `check_gluings.py bend` | no violation; equality at all 23400 edges | 11 s |
| `p2-comp-light-count` | `check_gluings.py marked`, `check_gluings.py light` | no violation | 5 s |
| `p2-comp-consequences` | `check_gluings.py moves`, `check_gluings.py transfer`, `check_gluings.py light`, `check_gluings.py blocks` | no violation | 15 s |
| examples: `p2-thm-hypersimplex`, `p2-ex-irreducible`, `p2-ex-degenerate`, after `p2-lem-transfer`, after `p2-cor-two-simplicial`, after `p2-cor-tet-oct`; counts over the census | `examples.py` | as in the text | 16 s |
| `p2-comp-ten`, first program | `search_level_10.py [i k]`, `search_level_10.py control` | no complex; controls found | 2 min, controls 1 min |
| `p2-comp-ten`, second program | `search_cells.py 10`, `search_cells.py control` | no complex; controls found | 5 s, 30 s |
| `p2-comp-eleven`, (11, 11) | `search_cells.py 11`, `search_cells.py 11 1 1` | no complex | 30 s each |
| `p2-comp-eleven`, (12, 12) | `search_cells.py 12a [i k]`, `search_cells.py 12b [i k]` | no complex | 5 min in 34 parts, 12 min in 70 parts |
| `p2-comp-eleven`, (12, 13) | `search_cells.py 13 [i k]` | no complex | 5 min in 40 parts |

The random tests use the seed 1 by default; other seeds can be given.

## Data

`census.py` reads the classification of the 4-polytopes with at most 9 vertices by M. Firsching [Fir20], <https://github.com/mo271/polytope-data>. It is not included. With `--download` the program fetches the lists (about 45 MB) and writes the elementary types to `data/census.txt`, which `check_census.py`, `examples.py` and `search_cells.py control` read.

## Library

`polytopes.py`: polytopes given by vertex-facet incidences; sections, cuts, formal gluings, removal moves, light elements, steps on 3-polytopes, canonical forms. `search_cells.c` is compiled and run by `search_cells.py`.
