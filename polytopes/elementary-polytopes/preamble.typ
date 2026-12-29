#import "/common/layout.typ": *
#import "@preview/cetz:0.4.0"

// Is there a list in the first paragraph of the body, or right at its start? Then the lead is what
// stands before the list, and main.typ keeps the header and the lead on the page of the first item.
#let split-at-list(body) = {
  let items = (enum.item, list.item)
  if body.func() in items { return (lead: none, rest: body) }
  if not body.has("children") { return none }
  let c = body.children
  let k = c.position(x => x.func() in items)
  if k == none { return none }
  let before = c.slice(0, k)
  while before.len() > 0 and (before.last() == [ ] or before.last().func() == parbreak) { before = before.slice(0, -1) }
  while before.len() > 0 and (before.first() == [ ] or before.first().func() == parbreak) { before = before.slice(1) }
  if before.any(x => x.func() == parbreak) { return none }
  (lead: if before.len() == 0 { none } else { before.join() }, rest: c.slice(k).join())
}
#let env(kind, name: none, italic: true, body) = {
  let style = if italic { emph } else { x => x }
  let head = if name != none [* (#name).*] else [*.*]
  let parts = split-at-list(body)
  figure(
    kind: "thm", supplement: kind, numbering: sec-numbering("1.1"), caption: none,
    if parts != none {
      metadata((head: head + if parts.lead != none [ #style(parts.lead)], text: style(parts.rest)))
    } else { head + [ ] + style(body) },
  )
}
#let theorem = env.with("Theorem")
#let proposition = env.with("Proposition")
#let lemma = env.with("Lemma")
#let corollary = env.with("Corollary")
#let conjecture = env.with("Conjecture")
#let question = env.with("Question")
#let definition = env.with("Definition", italic: false)
#let remark = env.with("Remark", italic: false)
#let example = env.with("Example", italic: false)
// a result of a program, stated with the programs that stand behind it
#let computation = env.with("Computation", italic: false)
#let known(kind, source, body) = env(kind, name: source, italic: kind not in ("Definition", "Example", "Remark"), body)

// ---------- the parts ----------
// The sections are numbered through all parts, so "Theorem 23.4" is unique in the whole text.
#let part-heading(n, title) = {
  pagebreak(weak: true)
  v(1em)
  heading(level: 1, numbering: none, outlined: true)[Part #numbering("I", n). #title]
}

// ---------- drawing helper ----------
#let vtx(p, name: none, anchor: "south", fill: black, r: 0.06) = {
  let an = anchor
  import cetz.draw: circle, content
  circle(p, radius: r, fill: fill, stroke: 0.6pt)
  if name != none { content(p, text(size: 8pt, name), anchor: an, padding: 0.12) }
}

#let acc = rgb("#c0392b")
#let lightblue = rgb("#cfdcf0")
