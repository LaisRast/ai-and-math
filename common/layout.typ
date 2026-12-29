// The common layout of all texts in this repository.
// Every text gets the same box at the start and the same line at the top of all later pages.

#let collection = "LaisRast/ai-and-math"
#let warning-line = [*Written and reviewed by AI* #sym.dot.c only parts checked by a human #sym.dot.c verify before you use anything]
#let warning-color = rgb("#9b2c1f")

#let please-read-this-first = block(
  width: 100%, inset: 10pt, stroke: 0.8pt + warning-color, fill: rgb("#fdf5f3"), above: 1.2em, below: 1.4em,
)[
  #set text(size: 9.5pt)
  #set par(justify: true)
  #text(fill: warning-color, weight: "bold")[Please read this first]

  *This text was written and reviewed by AI (Claude, by Anthropic). Only parts of it were checked by a human.* Laith Rastanawi contributed directions and ideas and checked some parts; how much differs from text to text.

  The errors found in the reviews were corrected. But no person has checked the text as a whole, and it is not peer-reviewed, so theorems and proofs may still contain errors.

  If you find something useful here, verify it yourself first. No priority is claimed. You may use everything freely, without asking and without mentioning this text.
]

// ---------- numbering ----------
// One shared counter for theorems, lemmas, ..., numbered within sections;
// this counter and the equation counter are reset at every level-1 heading.
#let sec-numbering(fmt) = (..n) => numbering(fmt, counter(heading).get().first(), ..n.pos())

#let env(kind, name: none, italic: true, body) = figure(
  kind: "thm", supplement: kind, numbering: sec-numbering("1.1"), caption: none,
  {
    if name != none [* (#name).*] else [*.*]
    [ ]
    if italic { emph(body) } else { body }
  },
)
#let theorem = env.with("Theorem")
#let proposition = env.with("Proposition")
#let lemma = env.with("Lemma")
#let corollary = env.with("Corollary")
#let conjecture = env.with("Conjecture")
#let question = env.with("Question")
#let definition = env.with("Definition", italic: false)
#let remark = env.with("Remark", italic: false)
#let example = env.with("Example", italic: false)
// a known result, stated with its source: #known("Theorem", "[Kal87, Thm 1]")[...]
#let known(kind, source, body) = env(kind, name: source, body)
#let proof(title: "Proof", body) = block(above: 0.7em, below: 1.1em)[_#title._ #body #h(1fr) $square$]
#let bib(key, body) = block(above: 0.55em, below: 0.55em)[[#key] #body]

// ---------- the page layout ----------
// Use: #show: text-layout.with(title: [...], plain-title: "...", abstract: [...])
#let text-layout(title: [], plain-title: "", abstract: [], body) = {
  set document(title: plain-title, description: "Written and reviewed by AI, only parts checked by a human. Verify before you use anything.")
  set page(
    paper: "a4", margin: (x: 2.7cm, top: 3cm, bottom: 2.7cm), numbering: "1",
    header: context if counter(page).get().first() > 1 { align(center, block(
      width: 100%, inset: (bottom: 4pt), stroke: (bottom: 0.5pt + warning-color),
      text(size: 8pt, fill: warning-color, warning-line),
    )) },
  )
  set text(size: 10.5pt, lang: "en")
  set par(justify: true, leading: 0.62em)
  set heading(numbering: "1.1")
  show heading.where(level: 1): it => {
    counter(figure.where(kind: "thm")).update(0)
    counter(math.equation).update(0)
    block(above: 1.8em, below: 0.9em, it)
  }
  show heading.where(level: 2): it => block(above: 1.3em, below: 0.7em, it)
  show link: set text(fill: blue.darken(30%))
  set table(stroke: 0.4pt, inset: 4.5pt)
  set enum(indent: 0.6em)
  set list(indent: 0.6em)
  // only equations with a label get a number
  set math.equation(numbering: sec-numbering("(1.1)"), supplement: none)
  show math.equation: it => {
    if it.block and not it.has("label") [
      #counter(math.equation).update(v => v - 1)
      #math.equation(it.body, block: true, numbering: none)#label("nolabel")
    ] else { it }
  }
  show figure.caption: set text(size: 9pt)
  // no line break between a number and the hyphen of "$3$-polytope", "$2$-face"
  show regex("-(polytopes?|faces?|cube|cells?|gons?|simplex|dimensional|spaces?|sphere|cycles?|simplicial|simple|connected|subsets?)\\b"): it => "\u{2011}" + it.text.slice(1)
  show figure.where(kind: "thm"): it => block(
    width: 100%, above: 1.1em, below: 1.1em, breakable: true,
    align(left, [*#it.supplement #context it.counter.display(it.numbering)*] + it.body),
  )

  align(center)[
    #text(size: 16pt, weight: "bold", title)
    #v(0.5em)
    #text(size: 9.5pt)[From the collection #link("https://github.com/" + collection, collection)]
  ]
  please-read-this-first
  block(inset: (x: 1.1cm), text(size: 9.5pt)[*Abstract.* #abstract])
  body
}
