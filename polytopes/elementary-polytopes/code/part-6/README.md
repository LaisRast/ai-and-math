# Programs for Part VI, face numbers of elementary polytopes

Python 3.10 or newer without further packages, except numpy for `dimension_5_potentials.py` and SageMath for `exceptional_polytope.py`; C++17 (compile with `g++ -O2 -std=c++17 -o name name.cpp`). Start the programs in this folder. The times are for one core of a laptop. A program that finds an error stops with an assertion, or prints FAIL or a number of differences that is not zero.

## Used in proofs

| Program | Statement | Time |
|---|---|---|
| `twelve_vertices.cpp`, argument `7` | Proposition: no elementary 2-simple and 2-simplicial 4-polytope with 12 vertices. The arguments `2` to `6` are controls: 0, 0, 1, 2, 1 polytopes | 12 s |
| `dimension_5_recursion.cpp`, argument `620` | Theorem on the 3-simplicial elementary 5-polytopes: the numbers M(N), their period and the comparison with the theorem | 1 s |
| `dimension_5_potentials.cpp`, argument `data/potential_321.txt` (also `336`, `351`, `573`) | Cone A_5 and the sharp inequalities for d = 5: all inequalities for the potentials, gamma, g, and the minimum over the last gluing | 5 s each |
| `dimension_5_potentials.py`, same arguments | The same, by a second program that shares no code with the first one | 15 s each |
| `dimension_5_families.py` | Cone A_5: the five families for the rays, and the cone with 12 rays and 12 facets | 1 s |
| `dimension_6_potentials.cpp` | The ten rays for d = 6: computes the potentials for the ten forms and the minima in the table | 15 s |
| `dimension_6_families.py` | The ten rays for d = 6: the families for the rays 3 to 10, and the family with p_0 = 0 | 2 s |

## Tests of statements that are proved by hand

| Program | Statement | Time |
|---|---|---|
| `dimension_4.py`, argument = largest number of vertices | Main theorem for d = 4: all types with at most n vertices, by gluing blocks, against the list of f-vectors; the five polytopes for the constructions; the table for the simplex | 5 s for `8`, 20 s for `9` |
| `gluings_all_dimensions.py`, arguments = seconds, seed | Polygon numbers, f-vector of a gluing, strips, number of the facets that contain a set, star lemma, seam lemma, lost pairs, inequalities for d = 5 | 20 s |
| `state_rules.py`, arguments = seconds, seed | The rules for the states at the simplex (d = 5, 6), hs(6), pyr(hs(5)) and pyr^2(K) against true facets | 20 s |
| `exceptional_polytope.py` (needs SageMath) | The lemma on the exceptional polytope Y, for all 3-polytopes with 7 or 8 vertices | 5 s |
| `free_configurations.py` | The table of free configurations and the lemma on the cone Gamma | 2 s |

`gluing.py` contains the functions for polytopes as lists of facets that the Python programs use. The number of the random tests depends on the time and on the computer.

## Data

`data/potential_*.txt`: the potentials for the four forms, one line for each state up to permutations. `data/dimension_5_families.txt`, `data/dimension_6_families.txt`: the trees of simplices for the rays. The formats are described in the programs. The potentials and the trees were found by searches that are not included; the programs here verify them completely.
