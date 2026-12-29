# Programs for Part V: Realization spaces are cells

No proof of Part V uses a computation. These programs test its statements. They need Python 3.10 or newer and no
other packages, and they use exact arithmetic. The times were measured on one core of a laptop.

| Program | Statement (label in the text) | Command | Time |
|---|---|---|---|
| `gluing_normal_form.py` | normal form of a gluing (`p5-thm-normal-form`), moves of the hypersimplices (`p5-lem-moves-hyp`) | `python3 gluing_normal_form.py` | 1 s |
| `equivariant_gluing.py` | dimensions in `p5-thm-cells` (table), equivariant gluing (`p5-thm-equivariant`) | `python3 equivariant_gluing.py dim`, `... sym` | 1 s each |
| `splitting.py` | the example with coordinates (`p5-ex-splitting`) | `python3 splitting.py` | 1 s |
| `elementary_types.py` | generates all elementary 4-polytopes with at most nine vertices; writes `data/elementary_types.txt` | `python3 elementary_types.py` | 10 s |
| `automorphism_groups.py` | orders of the groups (`p5-thm-symmetry-groups`), uncrossed sections (`p5-prop-uncrossed`) | `python3 automorphism_groups.py` | 5 s |
| `symmetry_reduction.py` | `p5-lem-two-crossing`, `p5-prop-uncrossed`, `p5-thm-flip-kind`, `p5-thm-symmetry-reduction` | see below | 1 to 7 s each |
| `moves_and_peeling.py` | `p5-thm-light` (1), `p5-thm-reduction`, `p5-thm-peelable` | see below | 7 to 10 s each |
| `polytopes.py` | library: canonical forms, sections, pieces, gluings | | |

Run `elementary_types.py` before `automorphism_groups.py` and before the runs with the argument `list`.
The numbers in the text come from these runs:

    python3 symmetry_reduction.py list
    python3 symmetry_reduction.py 4 1 3000
    python3 symmetry_reduction.py 5 1 500
    python3 symmetry_reduction.py 4 2 1500 all
    python3 symmetry_reduction.py 5 2 300 all
    python3 moves_and_peeling.py list
    python3 moves_and_peeling.py 4 1 1500
    python3 moves_and_peeling.py 5 1 800
    python3 moves_and_peeling.py 6 1 200

The arguments are the dimension, the seed and the number of types. A program stops with an error if a statement fails.
