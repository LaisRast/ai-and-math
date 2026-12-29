#import "../preamble.typ": *

#let fig-gale-diagram = cetz.canvas(length: 1.3cm, {
    import cetz.draw: *
    let p = ((1, 1), (1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (0, 0))
    let gr = (paint: gray, thickness: 0.7pt)
    line(p.at(0), p.at(6), stroke: gr)
    line(p.at(1), p.at(2), stroke: gr)
    line(p.at(1), p.at(4), stroke: (paint: acc, thickness: 1.2pt))
    vtx(p.at(0), name: $1$, anchor: "south-west")
    vtx(p.at(3), name: $4$, anchor: "north-east")
    vtx(p.at(6), name: $7$, anchor: "north-west")
    vtx(p.at(1), name: $2$, anchor: "west", fill: white)
    vtx(p.at(2), name: $3$, anchor: "south", fill: white)
    vtx(p.at(4), name: $5$, anchor: "east", fill: white)
    vtx(p.at(5), name: $6$, anchor: "north", fill: white)
  })
