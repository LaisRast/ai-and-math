# Programs for Part I

All computations are exact, over the rational numbers. The numbers of statements are those of Part I of the text. Every program is single-threaded and starts with a docstring that says what it checks, how to run it and what it prints. The times are from one core of a laptop.

The proofs of Part I use a computer in one place only: the list of Gale diagrams in the proof of Theorem 1.4 (`gale_seven.py`). All other programs check examples and numbers that the text marks as computed.

## Requirements

- Python 3. `gale_seven.py`, `small_examples.py` and `census_check.py` need nothing else.
- [SageMath](https://www.sagemath.org) 10 for the other programs (`python3` below is the Python of Sage; with older versions of Sage also `sage -python`).
- For the programs marked with *, the classification of the 4-polytopes with at most 9 vertices by M. Firsching [Fir20], <https://github.com/mo271/polytope-data>. It is not included. `./fetch_data.sh` downloads it to `data/firsching/` (about 45 MB); another folder can be given in the environment variable `FIRSCHING_DIR`.

## Which program checks which statement

| Statement | Command | Result | Time |
|---|---|---|---|
| Theorem 1.4 (`p1-thm-seven`), the case of 7 vertices and 7 facets | `gale_seven.py` (with `compare`*: also compares with [Fir20]) | 50 distributions, 24 types, 9 of them elementary, exactly one with 7 facets, and it is P_7 | 5 s |
| the same, from the face lattices of [Fir20] | `census_g2.py seven`* | the non-pyramids with g_2 = 0, f_0 + f_3 = 14 and at most 7 vertices are the bipyramid over the tetrahedron and P_7 | 3 s |
| the same with independent code; the four elementary types with f_0 + f_3 = 15 (after the proof of Theorem 1.4) | `census_check.py`* | 1, 3, 16, 240, 5953 elementary types with 5, ..., 9 vertices; one non-pyramid with (7, 7); two with (7, 8) and two with (8, 7) | 20 s |
| Example 6.3 (`p1-ex-d5`): c > g_2 in dimension 5 | `d5_examples.py` | (g_2, c) = (3, 5), (3, 5), (2, 3) | 15 s |
| the same with independent code; the second realization; the relation between the product stresses | `small_examples.py d5` | c = 5, 5, 3; the six product stresses have rank 5; c = 5 at the second realization | 5 s |
| after Conjecture 6.4: single 4-polytopes | `small_examples.py 4d` | (g_2, c) = (2, 1), (4, 2), (4, 2), (6, 3), (10, 4) | 5 s |
| after Conjecture 6.4: the 24-cell | `cell24.py big 4 rank` | g_2 = 10, c = 4 | 4 s |
| after Conjecture 6.4: the 2004 realizations with a stress | `stresses_db.py`* | 126 + 1878 realizations; c = 1 at 1956 and c = 2 at 48 of them; always 2c <= g_2 | 25 s |
| the same with independent code, and the injectivity of s(., A) for a random A | `stresses_check.py small`*, `stresses_check.py hunt 1 0 100000` | the same numbers; `inj_one_A: True` for all | 5 s, 1 min |
| after Conjecture 6.4: injectivity of s(., A) for a random A | `stress_map_rank.py small`*, `stress_map_rank.py hunt 1` | injective at all 2004 realizations | 10 s, 1 min |
| Remark 5.7 (`p1-rem-elem-sharper`) | `stress_conditions_rank.py small`* (also `hunt 10` for a sample of the realizations with 10 vertices) | the bound lies between g_2 and 5.6 g_2 and equals g_2 in 5 of 126 cases | 15 s, 40 s |
| after Proposition 6.8: which stresses come from a hyperplane | `hyperplane_stresses.py`* | 125 of 126 | 7 s |

`./run_all.sh` runs everything and writes the outputs to `output/`.

## Data

| File | Content |
|---|---|
| `data/02b-leftovers.tsv` | types with at most 9 vertices, given by their line in the files of [Fir20], with the corank of the Jacobian at the realization of [Fir20]. The 126 rows with `corank` > 0 are the ones used |
| `data/08-count-hunt.tsv.xz` | 1878 realizations of 4-polytopes with 10 vertices and c >= 1, with rational coordinates (last column). They were found by a random search, which is not included, and are not necessarily of distinct types |

## Libraries

`dpolytope.py`, `incidence.py`, `cell24_lib.py` (with Sage), `recheck_lib.py`, `fraction_lib.py` (plain Python), `firsching.py` (reads the lines of the files of [Fir20]), `paths.py` (folders). `stresses_check.py`, `census_check.py` and `small_examples.py` share no code with the other programs.
