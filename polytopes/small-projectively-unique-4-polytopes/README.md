# Small projectively unique 4-polytopes

> **Written and reviewed by AI, only parts checked by a human.** Laith Rastanawi contributed directions and ideas and checked some parts. Verify before you use anything. See the [main README](../../README.md).

**Read:** [`main.pdf`](main.pdf)

## What it is about

A polytope is projectively unique if all polytopes with the same face lattice are its images under projective transformations. For a long time only eleven such polytopes were known in dimension 4.

## What it claims

1. There is a projectively unique 4-polytope with 21 vertices and 24 facets, f-vector (21, 75, 78, 24).
2. For every n ≥ 0 there is one with 29 + n vertices and 29 + n facets.

That there are infinitely many projectively unique 4-polytopes was shown first by Aran S. Ziegler in a [preprint of December 2026](https://doi.org/10.5281/zenodo.25697872), with much larger polytopes and a different method.

## How it was checked

- By AI: several independent readings of all proofs.
- By computer: the signs of 113 explicit numbers (Lemma 5.1 and the appendix), with exact arithmetic.
- By a human: only parts, not the text as a whole.
- Where to look first for a mistake: the uniqueness proof (Sections 3.3 to 3.5) and, for the infinite family, the claim that the cuts are possible forever (Section 4.4). This is a guess by the AI, not a known gap.

## Files

| File | Content |
|---|---|
| `main.typ`, `preamble.typ`, `sections/`, `figures/` | source of the text |
| `code/exact_values.py` | computes all points and values of Section 5 exactly; plain Python 3 |
| `code/write_appendix.py` | writes the tables of the appendix: `python3 write_appendix.py ../sections/appendix.typ` |
| `code/polytopes-P-and-X0.sage` | the two polytopes for [SageMath](https://www.sagemath.org): `load("polytopes-P-and-X0.sage")` |

To build the PDF, run this in the main folder of the repository:

```
typst compile --root . polytopes/small-projectively-unique-4-polytopes/main.typ
```
