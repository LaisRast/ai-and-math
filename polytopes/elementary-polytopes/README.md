# Elementary polytopes

> **Written and reviewed by AI, only parts checked by a human.** Laith Rastanawi contributed directions and ideas and checked some parts. Verify before you use anything. See the [main README](../../README.md).

**Read:** [`main.pdf`](main.pdf) (329 pages; the introduction on the first pages has the main results)

## What it is about

A polytope of dimension d is called *elementary* if its toric number g₂ is 0; for d = 4 this means f₀₃ = 3(f₀ + f₃) − 10, where f₀₃ counts the pairs of a vertex and a facet that contains it. All 3-polytopes are elementary. The text shows that elementary polytopes of every dimension behave in many ways like 3-polytopes: they can be described completely by a gluing process, their realization spaces are cells, and three conjectures of Kalai from 1994 about them can be decided.

## What it claims

1. **Description.** For d ≥ 4 a d-polytope is elementary if and only if it can be glued from simplices, iterated pyramids over 3-polytopes with 4-connected graph, and iterated pyramids over hypersimplices Δ(m,2).
2. **Reduction.** A d-polytope, d ≥ 3, is elementary if and only if it can be reduced to the simplex by removing simple vertices and simplex facets.
3. **Realization spaces.** The realization space of an elementary polytope modulo affine maps is a cell of dimension f₀ + f_{d−1} − 2(d+1). There is a realization that shows all combinatorial symmetries.
4. **Conjectures of Kalai.** Every elementary polytope has a rational realization, and its graph is (d+1)-colourable. The stronger conjecture on the graphs obtained by triangulating the 2-faces is false for every d ≥ 4; there is a counterexample with 14 vertices for d = 4.
5. **Face numbers.** The f-vectors of the elementary 4-polytopes are determined. There are partial results for d ≥ 5.
6. **Uniqueness.** It is determined for which kinds of cuts the pieces in claim 1 do not depend on the choices.
7. **Projective uniqueness.** Exactly seven elementary 4-polytopes are projectively unique. A projectively unique 4-polytope with g₂ ≥ 1 cannot be reduced by the steps in claim 2, and neither can any polytope obtained from it by trading a vertex for a facet.

## The parts

| Part | Content | Uses |
|---|---|---|
| I | the incidence equations of elementary polytopes are independent; the seven projectively unique ones | – |
| II | the description in dimension 4 | I |
| III | uniqueness of the pieces | I, II |
| IV | the description in all dimensions; the conjectures of Kalai | I, II |
| V | realization spaces are cells; symmetric realizations | I, II, IV |
| VI | face numbers | II, IV |
| VII | 4-polytopes with g₂ ≥ 1 | I, II |

The counterexample in claim 4 can be checked by hand and needs almost nothing from the rest.

## How it was checked

- By AI: several readings of all proofs, the last one by readers that had not seen the earlier ones.
- By computer: claims 1 to 4 and 6 do not depend on a computation, apart from the four colour theorem in claim 4. In claim 5 one vector is excluded by a computer, and in claim 7 the list of seven uses a finite computation. Many statements of Parts VI and VII rest on computations; the text says so at each of them. The programs also test most of the statements that are proved by hand. The counterexample was confirmed by two programs that share no code.
- By a human: only parts, not the text as a whole.
- Where to look first for a mistake: the description in dimension 4, on which most of the text rests: the count for the edges (Propositions 15.10 and 15.12) and the proof of Theorem 16.2. This is a guess by the AI, not a known gap.

Some sources could not be consulted, or only in the version on the arXiv; then the numbers of quoted theorems may differ from the published version. In particular the number of the theorem of Courcelle that is used in Part VI, on pyramids of bounded tree-width, was not compared with the source.

## Files

| File | Content |
|---|---|
| `main.typ`, `introduction.typ`, `preamble.typ`, `references.typ`, `parts/` | source of the text |
| `code/part-1/` to `code/part-7/` | the programs, each folder with a `README.md` that says which program belongs to which statement |

To build the PDF, run this in the main folder of the repository:

```
typst compile --root . polytopes/elementary-polytopes/main.typ
```
