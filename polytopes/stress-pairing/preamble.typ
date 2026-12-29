#import "/common/layout.typ": *
#import "@preview/cetz:0.4.0"

// ---------- numbering in the appendices ----------
// After `in-appendix` is set in main.typ the section part of a number is a letter:
// Lemma A.1, equation (A.1).
#let in-appendix = state("in-appendix", false)
#let sec-numbering(fmt) = (..n) => numbering(
  if in-appendix.get() { fmt.replace("1", "A", count: 1) } else { fmt },
  counter(heading).get().first(), ..n.pos())
#let env(kind, name: none, italic: true, body) = figure(
  kind: "thm", supplement: kind, numbering: sec-numbering("1.1"), caption: none,
  {
    set block(breakable: true)  // lists inside a figure are unbreakable by default
    if name != none [* (#name).*] else [*.*]
    [ ]
    if italic { emph(body) } else { body }
  },
)
#let theorem = env.with("Theorem")
#let proposition = env.with("Proposition")
#let lemma = env.with("Lemma")
#let corollary = env.with("Corollary")
#let question = env.with("Question")
#let definition = env.with("Definition", italic: false)
#let remark = env.with("Remark", italic: false)
#let example = env.with("Example", italic: false)
#let known(kind, source, body) = env(kind, name: source, body)

// ---------- notation ----------
#let vb(x) = math.upright(math.bold(x))
#let spn = math.op("span")
#let conv = math.op("conv")
#let lk = math.op("lk")
#let orl = math.op("or")                 // orientation line or(W)
#let ann = math.op("ann")                // annihilator of a subspace
#let sign = math.op("sign")
#let Sfull = $S^"full"$
#let Planar = math.op("Planar")
#let Dep = math.op("Dep")
#let strm = math.op("str")               // strain map
#let pr = math.op("pr")
#let sd = math.op("sd")                  // subdivision map
#let Hom = math.op("Hom")
#let ip(a, b) = $lr(chevron.l #a, #b chevron.r)$   // pairings

// ---------- colours of the figures ----------
#let lblue = rgb("#cfdcf0")
#let dblue = rgb("#9db7dd")
