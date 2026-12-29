// The hypersimplex Delta(4,2) with its vertex labels and two shaded facets.
#import "../preamble.typ": *

#let octahedron = cetz.canvas(length: 0.72cm, {
  import cetz.draw: *
  let V = ("12": (0, 1.7), "34": (0, -1.7), "13": (-1.6, -0.1), "14": (0.45, -0.5), "24": (1.6, 0.1), "23": (-0.45, 0.5))
  line(V.at("12"), V.at("13"), V.at("14"), close: true, fill: blue.lighten(82%), stroke: none)
  line(V.at("34"), V.at("14"), V.at("24"), close: true, fill: orange.lighten(78%), stroke: none)
  let dashed = (paint: gray, dash: "dashed", thickness: 0.6pt)
  for e in (("12", "23"), ("34", "23"), ("13", "23"), ("24", "23")) { line(V.at(e.at(0)), V.at(e.at(1)), stroke: dashed) }
  for e in (("12", "13"), ("12", "14"), ("12", "24"), ("34", "13"), ("34", "14"), ("34", "24"), ("13", "14"), ("14", "24")) {
    line(V.at(e.at(0)), V.at(e.at(1)), stroke: 0.9pt)
  }
  let an = ("12": "south", "34": "north", "13": "east", "14": "north-east", "24": "west", "23": "south-west")
  for (k, p) in V { vtx(p, name: $vb(e)_(#k)$, anchor: an.at(k)) }
})
