#import "/common/layout.typ": *
#import "@preview/cetz:0.4.0"

// a result of a program
#let computation = env.with("Computation", italic: false)

// Notation
#let spn = math.op("span")
#let pyr = math.op("pyr")
#let vb(x) = math.upright(math.bold(x))
#let Sym = math.op("Sym")
#let gr(a, j) = $g_#a^#j$                       // sum of g_a over the faces of dimension j
#let rs(x, t) = $#x class("normal", |)_#t$      // restriction of a module to a linear subspace
#let Ls = $cal(L)$                              // the minimal extension sheaf
#let IH = math.upright("IH")

// Drawing
#let acc = rgb("#c0392b")
#let lightblue = rgb("#cfdcf0")
