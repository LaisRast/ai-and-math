# Projectively unique order polytopes of posets with large antichains

> **Written and reviewed by AI, only parts checked by a human.** Laith Rastanawi contributed directions and ideas and checked some parts. Verify before you use anything. See the [main README](../../README.md).

**Read:** [`main.pdf`](main.pdf)

## What it is about

The order polytope of a finite poset is the set of its order-preserving maps to the interval [0, 1]. A polytope is projectively unique if all polytopes with the same face lattice are its images under projective transformations. Bogart, Gouveia and Torres ([arXiv:2005.00640](https://arxiv.org/abs/2005.00640), Conjecture 5.8) conjectured that a projectively unique order polytope never comes from a poset with an antichain of size 3.

## What it claims

1. The order polytope of every poset whose Hasse diagram is a cycle with at least two minimal elements is projectively unique (Theorem 1.1).
2. So the conjecture is false for posets with d elements, for every d ≥ 6, and there are counterexamples with arbitrarily large antichains.
3. The same holds after chains are attached to the minimal and maximal elements (Corollary 7.1).
4. By computer: no counterexample has fewer than 6 elements; exactly 3 have 6 elements and exactly 25 have 7 elements (Proposition 8.1).

## How it was checked

- By AI: several independent readings of all proofs.
- By computer: Proposition 8.1, the numbers in Table 1, and the statement on graphic polytopes in the introduction. All computations are exact. The case of at most 6 elements was computed with two independent programs, the case of 7 elements and the statement on graphic polytopes with one program only.
- By a human: only parts, not the text as a whole.
- Where to look first for a mistake: the proof of Theorem 1.1 in Section 5, and Proposition 4.4, which reduces projective uniqueness to a statement on Gale diagrams. This is a guess by the AI, not a known gap.

Not settled: the statement numbers of the cited papers are those of the arXiv versions; the PhD thesis of J. C. Torres (2020), which treats the same subject, could not be read.

## Files

| File | Content |
|---|---|
| `main.typ`, `preamble.typ`, `sections/` | source of the text |
| `code/run_all.sh` | runs all programs below in the right order |

The programs need [SageMath](https://www.sagemath.org) (tested with version 10). The times are for one core of a laptop. The programs write their data to `code/data/` (about 2 MB, not included here).

| Program in `code/` | What it checks | Time |
|---|---|---|
| `enumerate_posets.py 7` | the numbers of posets with at most 7 elements; must run first | 10 s |
| `census.py N` | Proposition 8.1: certificates that order polytopes are not projectively unique; for N = 7 it can be run in parts, `census.py 7 first last` | N ≤ 6: 15 to 40 s; N = 7: 3 to 6 min |
| `certificate_2_3_2.py` | the certificate for the one poset that `census.py` does not settle | 1 s |
| `unique_slack.py census N` | Proposition 8.1: projective uniqueness of the 3 posets (N = 6) and 25 posets (N = 7), Table 2, Question 8.2 | 5 s |
| `independent/census.py 6`, `independent/gale_cert.py 5`, `independent/ctrl.py`, `independent/gb_generic.py` | parts (i) and (ii) of Proposition 8.1 with a second program | 1 min |
| `subdivide.py example`, `status N` (N = 1, ..., 7), `compare` | the example and the check of Proposition 7.2 in Section 7 | 30 s |
| `order_table.py exact` | Table 1 and the formula of Proposition 6.1 | 2 s |
| `graphic.py cycles 8` | the order polytopes of all 24 cycle posets with at most 8 elements are graphic (introduction) | 5 s |
| `lib.py`, `independent/lib.py` | common functions | |

Run `./run_all.sh` with a `python3` that can import the module `sage`. You can name another interpreter: `PYTHON=... ./run_all.sh`.

To build the PDF, run this in the main folder of the repository:

```
typst compile --root . polytopes/order-polytopes/main.typ
```
