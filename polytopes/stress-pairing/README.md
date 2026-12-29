# A linking pairing for the stresses of a 4-polytope and its polar

> **Written and reviewed by AI, only parts checked by a human.** Laith Rastanawi contributed directions and ideas and checked some parts. Verify before you use anything. See the [main README](../../README.md).

**Read:** [`main.pdf`](main.pdf)

## What it is about

The edges of a 4-polytope P, with diagonals in its 2-faces, form a bar framework. Its self-stresses form a space S(P) of dimension g₂(P), and g₂(P) = g₂(P\*) for the polar polytope P\*. In 1987 Kalai asked for a natural isomorphism between the two spaces of stresses.

## What it claims

1. There is an explicit bilinear pairing between S(P) and S(P\*): two stresses define two 1-cycles in the boundary 3-sphere, with coefficients in exterior powers, and the pairing is their linking number.
2. The pairing is well defined up to the choice of an orientation, symmetric in P and P\*, and perfect for every convex 4-polytope, rational or not.
3. It is compatible with connected sums along a tetrahedron and with the removal of a simple vertex, and it is given by a formula in a Schlegel diagram. There is an analogue for polygons.

The existence of a canonical perfect pairing of this kind was stated by T. Braden in 2006, with a sketch of proof and without a formula. Whether the two pairings agree is left open.

## How it was checked

- By AI: at least two readings of all proofs. Some of the sources could not be consulted; the text says which.
- By computer: the statements and the steps of the main proofs were tested with exact arithmetic on many polytopes (Section 8). No proof depends on these computations. After the last clean-up of the programs all of them were run again, two in shortened form: `census.py full 8 8` on every tenth type (105 of 1054), and `random_polytopes.py` with 100 of the 537 samples. The numbers in the text for these two are from earlier full runs.
- By a human: only parts, not the text as a whole.
- Where to look first for a mistake: the proof that the pairing is perfect (Section 5), in particular Proposition 5.10. This is a guess by the AI, not a known gap.

## Files

| File | Content |
|---|---|
| `main.typ`, `preamble.typ`, `sections/` | source of the text |
| `code/` | the programs, see below |

The programs need Python 3; most need `gmpy2`, some `numpy`, and `lk_fan.py` needs [SageMath](https://www.sagemath.org). `code/fetch_data.sh` downloads Firsching's lists of 4-polytopes with at most 9 vertices, which are not part of this folder. `code/run_all.sh` runs the short checks (about 3 minutes), `code/run_all.sh long` all of them (about 16 minutes). The times below are approximate.

| Program | What it checks | Time |
|---|---|---|
| `lk_direct.py`, `lk_random.py`, `lk_fan.py` | three implementations of the pairing (libraries) | |
| `cone_formula.py` | the formula in a Schlegel diagram (library) | |
| `examples.py`, `hull_lib.py`, `firsching.py`, `paths.py` | libraries | |
| `check_example.py`, `check_example_mirror.py` | Example 3.2 | 1 s each |
| `compare_direct.py`, `compare_fan.py` | the three implementations agree | 16 s, 16 s, 2 s |
| `cone_examples.py`, `cone_all_facets.py`, `cone_sign.py` | Proposition 3.6 and its sign | up to 15 s each |
| `invariance.py`, `direct_examples.py` | Theorem 3.3, Proposition 3.5, Theorem 4.1 on examples | 7 s, 20 s |
| `census.py` | the same and Theorem 5.1 on all types with at most 8 vertices, and on the list in `data/` | minutes |
| `symmetric_examples.py`, `random_polytopes.py` | Theorem 5.1 on symmetric and on random polytopes | 5 s, 3 min |
| `proof_steps.py` | the steps of the proof of Theorem 5.1 | 30 to 80 s for each mode |
| `operations.py`, `removal_lemmas.py` | Proposition 6.1 and Appendix A | up to 1 min, 10 s |
| `polygon.py`, `polygon_conewise_linear.py` | Propositions 7.1 and 7.2 | 1 s each |
| `count_simplicial.py` | the count of simplicial and simple types in Section 8 | 8 s |

To build the PDF, run this in the main folder of the repository:

```
typst compile --root . polytopes/stress-pairing/main.typ
```
