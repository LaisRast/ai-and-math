# Programs for Part VII

Many statements of Part VII about polytopes with few vertices rest on these programs; the text says where. The reductions are exact and combinatorial (they use only the vertex-facet incidences). Ranks are computed over the rational numbers. In the docstrings, statements are named by their labels in the source of the text, such as `p7-thm-two`. In the outputs the prime class C_n of the table `p7-tab-classes` is written `C_n` or `Pn`, and `D`, `E` are the classes of the product of two triangles and of the polytope 8-102.

Every program is single-threaded and starts with a docstring that says what it checks, how to run it and what it prints. The times are from one core of a laptop.

## Requirements

- Python 3. The programs that use [SageMath](https://www.sagemath.org) 10 are marked with S in the table below (`python3` is then the Python of Sage; with older versions of Sage also `sage -python`).
- The classification of the 4-polytopes with at most 9 vertices by M. Firsching [Fir20], <https://github.com/mo271/polytope-data>. It is not included. `./fetch_data.sh` downloads it to `data/firsching/` (about 45 MB); another folder can be given in the environment variable `FIRSCHING_DIR`. The programs marked with - do not need it.

Everything the programs write goes to `output/`.

## Which program checks which statement

| Statement | Command | Result | Time |
|---|---|---|---|
| `p7-prop-D`, after `p7-tab-shephard` | `primes_flip_graph_small.py` (S); independent code: `independent_load.py`, `independent_four.py` | the types with g_2 = 1, f_0 + f_3 = 15 are 6-4, 7-8, 8-5, 9-1, joined by flips in a path; 6-3, 7-4, 8-1 have no flips | 4 s; 40 s |
| `p7-ex-gyro` | `primes_gyrobifastigium.py` (S, -), `gyrobifastigium_class.py` (S, -) | prime class with 14 members; none is polar to a member | 3 s |
| `p7-thm-one-census`, first implementation | `primes_decompose.py census 1` (S) | 20299 types, one prime class | 7 min |
| the same, second implementation | `census_incidences.py 1` (S), `census_classes.py 1` | the same | 40 s, 9 s |
| the same, independent code, five orders of the reducing steps | `independent_load.py`, then `independent_reduce.py split`, `move`, `any 1`, `any 2`, `any 3` | `result {True: 20299}` each time | 25 s, 20 s each |
| the same, with all convex hulls of [Fir20] recomputed and the moves compared with geometry | `independent_census_checks.py` | `bad 0` in all five orders | 22 min |
| after `p7-thm-one-census`: 1566 types with 10 to 13 vertices | `primes_random_pool.py replay` (S, -) | all reduce to D | 50 s |
| after `p7-thm-one-census`: the larger search | `larger_sample.py 200` (-) | the 1252 types that have only flips: g_2 = 1, coordinates correct, reduced to D | see below |
| `p7-prop-polygon`, k = 4, 5, 6 | `primes_path.py 4`, `5`, `6` (S, -) | sequences of 9, 11, 11 moves | 2 s, 3 s, 20 s |
| `p7-prop-polygon`, `p7-tab-eleven` | `primes_polygon_family.py check` (S, -), `polygon_family_replay.py` (S, -) | the eleven moves are correct for k = 7, ..., 40; 15 facets are touched | 2 s |
| `p7-thm-two`, `p7-tab-classes` | `census_incidences.py 2` (S), `census_classes.py 2`, `classes_analysis.py`, `classes_tables.py` | 127 types reduce to two members of D, 44084 to one of 44 prime classes; all classes of the table with their sizes | 80 s, 3 min, 2 min, 5 s |
| the same, comparison with the first implementation and with independent code | `validate_unit.py 10` (S), `validate_e2e.py 560` (S), `independent_check_g2_2.py` | no disagreement | 3 s, 7 min, 15 s |
| after `p7-tab-classes`, `p7-thm-obstructed`, `p7-q-unique`: single numbers | `classes_facts.py` | last line `all numbers of the text reproduced: True` | 5 s |
| `p7-fig-flipgraph` | `figure_flipgraph.py` | 19 members, 28 flips | 1 s |
| paragraph "Invariants" | `linear_invariants.py 1000` | 67 linear functions, only the constants and f_0 + f_3 are invariant | 40 s |
| `p7-thm-obstructed` | `primes_obstructed_table.py` (S) | 126 types, 62 prime classes | 30 s |
| `p7-thm-everywhere` | `peelable_classes.py` | a flag-peelable member in each of the 43 classes; the prism tube and the ordering for 8-102 | 5 s |
| after `p7-q-unique` | `all_outcomes.py 1 3600 23`, then `all_outcomes.py 2 7200 23` | one outcome for every type with f_0 + f_3 <= 23 | 7 min, 18 min |
| the same, random reductions | `random_order.py 2 6000 3 330 1`, `random_order.py 1 0 2 200 1` | no type with two outcomes | 5 min, 3 min |
| `p7-prop-cut-classes`, `p7-ex-cut`, `p7-cor-cut-c` (3) | `gsec_reps.py` (-); independent code: `independent_sections.py` (-) | the 19 classes with essential sections | 1 s |
| after `p7-prop-cut-classes` | `gsec_classes.py 2000 600` (-), `census_incidences.py 0` (S), `gsec_census.py 600` | constant on the 34 classes with at most 2000 members; agrees with the reduction of all 44211 types (127 + 43012 + 1072) | 25 s, 15 s, 70 s |
| `p7-ex-cut` with coordinates | `independent_cut_c8.py` | 8-672 is cut into two simplicial polytopes with f = (6, 15, 18, 9) | 1 s |
| after `p7-eq-cut-c` | `cut_corank.py` (S) | c(P) = c(Q_1) + c(Q_2) for 889 sections | 1 min |

`./run_all.sh` runs everything except the long programs (about 15 minutes); `./run_all.sh long` runs also `primes_decompose.py census 1`, `independent_census_checks.py`, `validate_e2e.py`, `random_order.py` and `all_outcomes.py` (about 90 minutes).

## What is not included

- The larger search for types with g_2 = 1 (131358 types with up to 70 vertices). Its programs and records are too large. The text uses it as evidence for a conjecture only. Included are the 1252 types of this search that have at least ten vertices, at least ten facets and only flips: `data/larger-search-only-flips.tsv.xz`, 1165 of them with rational coordinates. For the largest types the reduction can be slow; `larger_sample.py 40` takes the types with f_0 + f_3 <= 40.
- The random search that found the 1566 types of `primes_random_pool.py replay` can be repeated with `primes_random_pool.py 1 100000 1 13 450655` (15 minutes).

## Data

| File | Content |
|---|---|
| `data/02b-leftovers.tsv` | types with at most 9 vertices, given by their line in the files of [Fir20], with the corank of the Jacobian at the realization of [Fir20] (computed in Part I); the 126 rows with `corank` > 0 are the obstructed types |
| `data/25-random-pool-g2-1.tsv.xz` | the 1566 types with g_2 = 1 and 10 to 13 vertices, with coordinates |
| `data/28-classes.json` | the 49 prime classes with g_2 = 2: size, one member, the members with at most 9 vertices |
| `data/28-types.tsv.xz` | the outcome of the reduction for each of the 44211 types with g_2 = 2 (written by `classes_tables.py`) |
| `data/28-tables.md` | the table of the classes with more columns (written by `classes_tables.py`) |
| `data/larger-search-only-flips.tsv.xz` | see above |

## Implementations

1. `removal_moves.py`, `primes_*.py`: with Sage; sets of vertices, canonical forms by Sage.
2. `fast_primes.py` and the programs that import it, among them `census_classes.py` and `gsec*.py`: plain Python, bit masks, own canonical form. The incidences are read from [Fir20] with `census_incidences.py`.
3. `independent_*.py`: own convex hulls, moves and isomorphism test; they share only `paths.py` with the others, and the class representatives in `data/28-classes.json`.

Other libraries: `gsec.py` (sections and pieces), `invariants.py`, `names.py` (numbering of the classes), `firsching.py`, `paths.py`.
