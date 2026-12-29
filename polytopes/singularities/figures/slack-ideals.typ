#import "../preamble.typ": *
#let slP = ((1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,1),(1,1,0),(1,0,-1),(0,1,2),(1,-1,-2),(3,1,0),(0,1,3),(3,5,6),(3,4,6))
#let slLines = ((0,1,5,9),(0,2,6),(0,3,4),(0,7,8),(1,2,4,7,10),(1,11,12),(2,3,5),(3,6,7),(3,8,9,11),(3,10,12),
  (4,5,6,8),(5,10,11),(7,9,12))
#let sldot(a, p) = a.at(0) * p.at(0) + a.at(1) * p.at(1) + a.at(2) * p.at(2)
// affine chart: the line x + 3y - 2z = 0 is at infinity
#let slchart(p) = {
  let d = sldot((-1, -3, 2), p)
  (1.25 * sldot((-4, -4, 4), p) / d, 1.25 * sldot((4, 3, -2), p) / d)
}

#let fig-double-point = grid(columns: 2, column-gutter: 0.9cm, align: horizon,
    cetz.canvas(length: 1.1cm, {
      import cetz.draw: *
      let pts = slP.map(slchart)
      let seg(l, st) = {
        let ps = l.map(i => pts.at(i))
        let far = (0, 1, 0)
        for i in range(ps.len()) { for j in range(i) {
          let dd = calc.pow(ps.at(i).at(0) - ps.at(j).at(0), 2) + calc.pow(ps.at(i).at(1) - ps.at(j).at(1), 2)
          if dd > far.at(2) { far = (i, j, dd) }
        } }
        let (p, q) = (ps.at(far.at(0)), ps.at(far.at(1)))
        let e = 0.22 / calc.sqrt(far.at(2))
        line((p.at(0) + e * (p.at(0) - q.at(0)), p.at(1) + e * (p.at(1) - q.at(1))),
          (q.at(0) + e * (q.at(0) - p.at(0)), q.at(1) + e * (q.at(1) - p.at(1))), stroke: st)
      }
      for l in slLines {
        let chain = l == (5, 10, 11) or l == (1, 11, 12) or l == (3, 10, 12)
        seg(l, if chain { 0.9pt + black } else { 0.5pt + luma(130) })
      }
      seg((6, 9, 10), 1.1pt + acc)
      let an = ("south-west", "south-east", "south-east", "north-east", "south", "east", "west",
        "north-west", "north-west", "north-west", "south-east", "south-east", "north-west")
      // labels between the lines: direction and distance
      let polar = ("3": (-64deg, 0.27), "5": (194deg, 0.24), "6": (8deg, 0.25), "9": (-24deg, 0.29))
      for (i, p) in pts.enumerate() {
        if str(i) in polar {
          let (t, r) = polar.at(str(i))
          vtx(p, r: 0.05)
          content((p.at(0) + r * calc.cos(t), p.at(1) + r * calc.sin(t)), text(size: 8pt)[#i])
        } else { vtx(p, name: [#i], anchor: an.at(i), fill: if i >= 10 { white } else { black }, r: 0.05) }
      }
    }),
    cetz.canvas(length: 0.82cm, {
      import cetz.draw: *
      let (lo, hi) = (1.2, 4.6)
      line((lo, lo), (hi, lo), stroke: 0.5pt, mark: (end: ">", fill: black))
      line((lo, lo), (lo, hi), stroke: 0.5pt, mark: (end: ">", fill: black))
      line((lo, lo), (hi - 0.2, hi - 0.2), stroke: 0.5pt + luma(130))
      let gr = ()
      for k in range(61) {
        let t = lo + 0.1 + (hi - lo - 0.55) * k / 60
        gr.push((t, 9 / (6 - t)))
      }
      gr = gr.filter(q => q.at(1) < hi - 0.1)
      line(..gr, stroke: 0.9pt + black)
      line((3, lo), (3, 3), stroke: (paint: luma(130), thickness: 0.4pt, dash: "dashed"))
      vtx((3, 3), fill: acc, r: 0.07)
      content((3, lo), text(size: 8pt)[$3$], anchor: "north", padding: 0.12)
      content((hi, lo), text(size: 8pt)[$sigma$], anchor: "north", padding: 0.12)
      content((lo, hi), text(size: 8pt)[$sigma'$], anchor: "east", padding: 0.12)
      content((hi - 0.2, hi - 0.3), text(size: 8pt)[$sigma' = sigma$], anchor: "north-west", padding: 0.08)
      content((3.25, 2.35), text(size: 8pt)[$sigma' = 9 \/ (6 - sigma)$], anchor: "west", padding: 0.08)
    }),
  )
