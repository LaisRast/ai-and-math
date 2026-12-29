# Elliptic realizations of hypersimplices and the dimension of their realization spaces

> **Written and reviewed by AI, only parts checked by a human.** Laith Rastanawi contributed directions and ideas and checked some parts. Verify before you use anything. See the [main README](../../README.md).

**Read:** [`main.pdf`](main.pdf)

## What it is about

The hypersimplex Δ(n,k) is the convex hull of the 0/1-vectors of length n with k ones. Its realization space is the space of all polytopes with the same face lattice. Counting unknowns minus equations gives a "natural guess" for its dimension. For most hypersimplices this guess is far too small. Grande, Padrol and Sanyal proved an upper bound for the dimension.

## What it claims

For 3 ≤ k ≤ n − 3, and modulo projective transformations:

1. At the standard hypersimplex the realization space has dimension exactly n + 1.
2. There is an explicit family of realizations of this dimension, built from the Weierstrass σ-function.
3. At generic points of the family the realization space is a smooth manifold of dimension n + 1. This rests on one exact rank computation for Δ(6,3).
4. For n ≤ 8 every realization close to the standard one comes from the Zariski closure of the family. This rests on computer algebra.

Nothing is claimed about realizations far from the standard one and from the family.

## How it was checked

- By AI: several independent readings of all proofs.
- By computer: claims 3 and 4 in part, and the tables, with exact arithmetic. For n = 8 some of the steps are computed modulo the prime 32003; the text explains why this is enough.
- By a human: only parts, not the text as a whole.
- Where to look first for a mistake: the bound for the dimension of the cone in Theorem 6.4, in particular the lemma on the fibres (Lemma 6.8). This is a guess by the AI, not a known gap.
- Several theorem numbers in textbooks and older papers are quoted from other publications that cite them, because we could not open the books: [Sha13], [BCR98], [BH93], [Got66], [Sta78]. [GPS18], [Whe15] and [KZ95] were read in their arXiv versions.

## Files

| File | Content |
|---|---|
| `main.typ`, `preamble.typ`, `sections/`, `figures/` | source of the text |
| `code/hand_checks.py` | repeats computations that the text does by hand (Lemma 4.4, Corollary 6.5, Lemma 6.9), tests Proposition 4.1 in floating point, and checks Figure 4; plain Python 3, less than a second |
| `code/cone_checks.py` | Proposition 7.1 (`prime 6`, `prime 7`, `prime 8`, `hs 8 0`) and the case n = 9 (`hs 9 0`); 1 to 7 seconds each |
| `code/independent_checks.py` | the same with separate code (`quad 6`, `quad 7`, `quad 8`), and the ranks for Theorem 8.1 (`tan 6 3`, `tan 7 3`); 1 to 7 seconds each |
| `code/pfaffian6.py` | Remark 7.2; 2 seconds |
| `code/family.py` | the rank in the proof of Theorem 8.1 (`6 3`) and Remark 8.6 (other pairs); 1 to 3 seconds each |
| `code/stresses_table.py` | Table 1, directly from the incidence equations; 10 seconds to 1 minute (the row (10,5) takes most of it) |
| `code/run_all.sh` | runs everything; one to three minutes |

All programs except `hand_checks.py` need [SageMath](https://www.sagemath.org) (version 10) and are started with its Python: `python3 family.py 6 3` (with older versions of Sage also `sage -python family.py 6 3`).

To build the PDF, run this in the main folder of the repository:

```
typst compile --root . polytopes/hypersimplices/main.typ
```
