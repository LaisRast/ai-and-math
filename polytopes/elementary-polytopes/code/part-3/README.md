# Programs for Part III

They check statements of the text on examples. No proof uses them, except that the list of 3-polytopes in the corollary on `f0 + f3 <= 19` is computed (by `examples.cpp`).

Compile with `g++ -O2 -std=c++17 -o NAME NAME.cpp`. The Python programs need Python 3 and no packages. Times are for one core of a laptop.

| Program | Call | Checks | Time |
| --- | --- | --- | --- |
| `levels.cpp` | `levels 12 11` | the complete lists of the elementary types up to level 12: numbers of types, pyramids, flip classes, section-prime and section-irreducible types; types with only flips; kinds of moves up to level 11 | less than 1 minute |
| | `levels 13` | the same without kinds of moves, up to level 13 | 2 minutes |
| `uniqueness.cpp` | `uniqueness levels:9 lemmas` | the lemmas on crossing sections and on compatible and incompatible pairs, on all types up to level 9 | seconds |
| | `uniqueness levels:9 ends I J` | whether the final pieces are unique for cuts with `m <= I` in `P` and `m <= J` in the polar (`J = -1`: the polar is not cut) | seconds; about 20 s for level 10 |
| | `uniqueness levels:9 proper M` | the same for cuts along proper sections | seconds |
| | `uniqueness rand:1:2000:14 lemmas` | the lemmas on 2000 random gluings with at most 14 vertices | less than 1 minute |
| | `uniqueness FILE MODE ...` | the same for a file with one polytope per line, see below | |
| `local.cpp` | `local 10 9` | the local criteria for sections, up to level 10; the search for local triangulations up to level 9 | about 1 minute |
| `examples.cpp` | `examples` | the single examples: 7-4, 7-11, 7-12, 8-50, the hypersimplex and its flip class, the three types of level 12 with only flips, section-irreducible 3-polytopes with at most 18 edges | seconds |
| `pushed_test.cpp` | `pushed_test 16 400` | pushed pyramids `P(L, D)` for all `L` with at most 16 edges and at most 400 sets `D` for each: polarity, sections, the criterion on `J`, the two families; the polytopes `P_U` | seconds |
| `pushed_hulls.py` | `python3 pushed_hulls.py SEED SECONDS` | the facets of `P(L, D)` by exact convex hulls of random coordinates | as given |
| `seven_four.py` | `python3 seven_four.py` | the type 7-4 as a pushed pyramid in a more general sense | instant |
| `flips.cpp` | `flips 4 21` | the number of flips before a move with `q >= 1`, for the polytopes `K^(n)`, `n <= 4`, the icosahedron, and all 3-polytopes with at most 21 edges | about 1 minute |

`polytope.h`, `three.h`, `pushed.h` and `hull.py` are libraries. A polytope is a list of facets, each a bit mask of its vertices.

## The 4-polytopes with at most eight vertices

The first column of the table on uniqueness uses all 4-polytopes with at most eight vertices. The list is due to M. Firsching (*The complete enumeration of 4-polytopes and 3-spheres with nine vertices*, Israel J. Math. 240 (2020)) and is not included. It can be downloaded from <https://firsching.ch/polytopes>. `read_enumeration.py` turns such files into the input format of `uniqueness`; the head of the program describes the format that it expects.
