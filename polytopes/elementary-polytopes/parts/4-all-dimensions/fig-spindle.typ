#import "notation.typ": *
#let fig-spindle() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let diag = 1.1pt + acc
    let th = 0.7pt
    let S = (0, 3.0)
    let rot(l, w) = (S.at(0) + l * calc.sin(w * 1deg), S.at(1) - l * calc.cos(w * 1deg))
    let l = 1.75
    let a = rot(l, -50)
    let p = rot(l, -8)
    let b = rot(1.87 * l, -29)
    let g = rot(l, 50)
    let q = rot(l, 8)
    let e = rot(1.87 * l, 29)
    for (x, y) in ((a, b), (a, p), (b, p), (a, S), (p, S), (e, g), (e, q), (g, q), (g, S), (q, S)) { line(x, y, stroke: th) }
    line(b, e, stroke: diag)
    vtx(S, name: $s$, anchor: "south")
    vtx(a, name: $a$, anchor: "east")
    vtx(p, name: $p$, anchor: "north")
    vtx(b, name: $b$, anchor: "north-east")
    vtx(g, name: $g$, anchor: "west")
    vtx(q, name: $q$, anchor: "north")
    vtx(e, name: $e$, anchor: "north-west")
    content((0, -0.75), text(size: 9pt)[(a) the graph $H$])
    let o = (6.9, 0)
    let at(x, y) = (o.at(0) + x, o.at(1) + y)
    let box(x0, x1, lab) = rect(at(x0, 0.95), at(x1, 2.25), radius: 0.15, fill: lightblue, stroke: 0.6pt, name: lab)
    let r = at(1.9, 3.2)
    let f = at(0.1, 0.1)
    let F = at(3.7, 0.1)
    for x in (-0.75, -0.2, 0.35, 0.9) { line(r, at(x + 0.1, 2.25), stroke: 0.45pt + luma(90)); line(f, at(x + 0.05, 0.95), stroke: 0.45pt + luma(90)) }
    for x in (2.8, 3.35, 3.9, 4.45) { line(r, at(x + 0.05, 2.25), stroke: 0.45pt + luma(90)); line(F, at(x + 0.05, 0.95), stroke: 0.45pt + luma(90)) }
    box(-0.9, 1.75, "H")
    box(2.05, 4.7, "HH")
    content(at(0.42, 1.6), align(center, text(size: 8.5pt)[$H$ \ $a, b, e, g; p, q, s$]))
    content(at(3.38, 1.6), align(center, text(size: 8.5pt)[$H'$ \ $A, B, E, G; p, q, s$]))
    line(f, F, stroke: diag)
    vtx(r, name: $r$, anchor: "south")
    vtx(f, name: $f$, anchor: "north-east")
    vtx(F, name: $F$, anchor: "north-west")
    content(at(1.9, -0.75), text(size: 9pt)[(b) the graph $Gr(P, Tr)$])
  }),
  caption: [The proof of @p4-thm-counterexample. (a) The Moser spindle $H$. In a colouring with three colours $b$ and $s$ have the same colour, and so do $e$ and $s$; but $b e$ (red) is a bar. So $H$ needs four colours.
    (b) The vertex $r$ is joined to all vertices of $H$ and of its mirror image $H'$, and $f$ and $F$ are joined to all vertices of $H$ and of $H'$, respectively. The graphs $H$ and $H'$ have the vertices $p$, $q$, $s$ in common.
    With five colours $r$ and $f$ would have the same colour, and so would $r$ and $F$; but $f F$ (red) is a bar.],
)
