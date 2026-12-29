# The lower bound inequalities for general convex polytopes

> **Written and reviewed by AI, only parts checked by a human.** Laith Rastanawi contributed directions and ideas and checked some parts. Verify before you use anything. See the [main README](../../README.md).

**Read:** [`main.pdf`](main.pdf)

## What it is about

The lower bound theorem says how many faces of each dimension a simplicial polytope with n vertices must have at least. For general polytopes it is false. In 1994 Gil Kalai conjectured (Conjectures 17 and 18 in *Some aspects of the combinatorial theory of convex polytopes*) how it has to be corrected.

## What it claims

1. Kalai's Conjecture 17 holds for all convex polytopes. In dimension d ≥ 4, equality for one k ≥ 1 holds only for the elementary polytopes, those with g₂ = 0. The conjecture also includes abstract polytopes; for them nothing is claimed.
2. The case of facets: the number of incident pairs of a vertex and a facet is at least (d−1)(f₀ + f_{d−1}) − (d+1)(d−2).
3. Kalai's Conjecture 18, the generalized lower bound inequalities, holds for all convex polytopes, after a correction of the indices.

We did not find these proofs in the literature, but the search was limited (Section 1.3). The proofs use the hard Lefschetz theorem of Karu and other published theorems on combinatorial intersection cohomology.

## How it was checked

- By AI: several separate readings of the main proofs; the last ones found no gap. The published theorems that are quoted were not checked again.
- By computer: tests on examples and in small dimensions, see below. No proof depends on them.
- By a human: only parts, not the text as a whole.
- Where to look first for a mistake: Lemma 4.1, on which the inequalities rest except in the case of facets, and the case of equality (Section 5). This is a guess by the AI, not a known gap.

## Files

| File | Content |
|---|---|
| `main.typ`, `preamble.typ`, `sections/`, `figures/` | source of the text |
| `code/check_identities.py` | Computation 8.1: the identities of the text for all polytopes of dimension at most 9; exact, a few seconds |
| `code/check_inequalities.py` | Computation 8.2 and Table 1: all inequalities and equality cases on 31 polytopes; exact, less than two minutes |
| `code/random_search.py` | Computation 8.3: random polytopes, floating-point; the arguments of the runs in the text were `5 5000 1 1 16`, `5 5000 2 2 12`, `6 3000 3 1 16`, `6 3000 4 2 13`, `7 300 5 1 15`, `7 700 7 1 15`, `7 300 6 2 13`; each takes less than a minute |
| `code/check_certificates.py` | Computation 8.4: checks `certificates.json`; exact, a few seconds |
| `code/find_certificates.py` | makes `certificates.json` with linear programs; less than two minutes |
| `code/flag_functionals.py`, `code/lattices.py` | modules used by the programs above |

The programs are written in Python 3. Only `random_search.py` and `find_certificates.py` need numpy and scipy.

To build the PDF, run this in the main folder of the repository:

```
typst compile --root . polytopes/lower-bound-inequalities/main.typ
```
