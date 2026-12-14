// Copyright (C) 2026 Masaya Taniguchi
// SPDX-License-Identifier: GPL-3.0-or-later

// Only authored source is interpreted. All Isabelle values stay data.
#let data = json("isabelle.json")
#let teal = rgb("#14675f")
// Exports use theory-local indices. Resolve them once in document order.
#let starts = (:)
#let facts = (:)
#let location(x) = x.theory + ":" + x.line
#for (i, x) in data.enumerate() {
  if x.theory not in starts { starts.insert(x.theory, i) }
  if x.kind == "theorem" {
    if x.ref in facts {
      panic("Duplicate theorem label " + x.ref + " at " +
        facts.at(x.ref).location + ", " + location(x))
    }
    facts.insert(x.ref, (number: facts.len() + 1, location: location(x)))
  }
}
#for x in data {
  if x.kind == "ref" and x.ref not in facts {
    panic("Unresolved theorem reference " + x.ref + " at " + location(x))
  }
}
#let entries = data.enumerate().filter(p => p.last().kind == "idx")
#let levels = (chapter: 1, section: 1, subsection: 2, subsubsection: 3, paragraph: 4)

#let runs(nodes, role: "plain") = {
  let result = ()
  for node in nodes {
    if type(node) == str {
      result.push((role: role, value: node))
    } else {
      let k = node.tag
      let next = if k in ("free","var","bound","tfree","tvar","const","tconst","delimiter","break") {k} else {role}
      result += runs(node.children, role: next)
    }
  }
  result
}

// Reconstruct Isabelle symbol controls across Pretty block boundaries.
#let math-body(nodes) = {
  let out = []
  let stack = ()
  let single = none
  for r in runs(nodes) {
    let variable = r.role in ("free","var","bound","tfree","tvar")
    for c in r.value.clusters() {
      if c in ("⇘","⇗") {
        stack.push((out,c))
        out = []
      } else if c in ("⇙","⇖") {
        let (before, op) = stack.pop()
        assert((op,c) in (("⇘","⇙"),("⇗","⇖")), message: "Unbalanced Isabelle script")
        out = before + if op == "⇘" {math.attach([],br:out)} else {math.attach([],tr:out)}
      } else if c in ("⇩","⇧") {
        single = c
      } else {
        let glyph = if c in (" ","\n") {h(.23em)}
          else if variable {math.italic(c)} else {text(c)}
        out += if single == "⇩" {math.attach([],br:glyph)}
          else if single == "⇧" {math.attach([],tr:glyph)} else {glyph}
        single = none
      }
    }
  }
  assert(stack.len() == 0 and single == none, message: "Incomplete Isabelle script")
  out
}

#let formula(nodes) = math.equation(math-body(nodes))
#let markup(tag, cls, body) = html.elem(tag, attrs: (class: cls), body)
#let code(x) = context {
  let content = for tok in x.tree {
    let s = tok.children.join("")
    if target() == "html" {markup("span", tok.tag, text(s))}
    else {
      let color = (command: teal, keyword: rgb("#674186"), inner: rgb("#173f78"),
        comment: gray, number: rgb("#903d23")).at(tok.tag, default: rgb("#273643"))
      text(font: "DejaVu Sans Mono", size: .82em, fill: color,
        weight: if tok.tag == "command" {"bold"} else {"regular"}, s)
    }
  }
  if target() == "html" {markup("pre", "isar " + x.kind, content)}
  else {block(above: .4em, below: .4em, inset: (left: if x.kind == "proof" {1.6em} else {0pt}), content)}
}

#let fact(x) = {
  let n = facts.at(x.ref).number
  let title = [*Theorem #n*~#text(x.ref)]
  let content = context {
    if target() == "html" {
      markup("div","theorem", [#title #linebreak() #formula(x.tree)])
    } else {
      block(width: 100%, breakable: false, above: 10pt, below: 10pt,
        inset: (left: 11pt, y: 2pt), stroke: (left: 1.3pt + teal))[
        #text(fill: teal, size: .92em, title) #linebreak()
        #formula(x.tree)
      ]
    }
  }
  [#content#label("thm-" + str(n))]
}

#let isa(i) = {
  let x = data.at(i)
  let k = x.kind
  if k in levels {
    heading(level: levels.at(k), for part in x.tree {
      if part.tag == "prose" {text(part.children.join(""))} else {formula(part.children)}
    })
  } else if k == "prose" {text(x.value.replace("\n", " "))}
  else if k == "proof" and sys.inputs.at("proofs", default: "show") == "hide" {none}
  else if k in ("proof","statement") {code(x)}
  else if k == "theorem" {fact(x)}
  else if k == "ref" {
    let n = facts.at(x.ref).number
    link(label("thm-" + str(n)))[Theorem #n]
  } else if k == "idx" {
    [#emph(x.ref)#label("ix-" + str(i))]
  } else if k == "cite" {cite(label(x.ref))}
  else {formula(x.tree)}
}

#let in-theory(name) = i => isa(starts.at(name) + i)

#let subject-index(title: "Index") = {
  let terms = entries.map(p => p.last().ref).dedup().sorted(key: lower)
  if terms.len() > 0 {
    heading(level: 1, numbering: none, title)
    for (j, term) in terms.enumerate() {
      if j > 0 { [ · ] }
      let hits = entries.filter(p => p.last().ref == term)
      for (n, hit) in hits.enumerate() {
        let id = label("ix-" + str(hit.first()))
        if n > 0 { [, ] }
        context if target() == "html" {
          link(id, if n == 0 {term} else {str(n + 1)})
        } else {
          if n == 0 { [#term~] }
          link(id, str(counter(page).at(id).first()))
        }
      }
    }
  }
}

// Typst 0.14 drops ordinary equations in HTML unless explicitly framed.
#let article(title: none, subtitle: none, body) = {
  set document(title: title)
  set raw(syntaxes: ("isabelle.sublime-syntax",))
  set page(paper: "a4", margin: (x: 24mm, top: 26mm, bottom: 24mm),
    header: [#text(fill: teal,size: 9pt,smallcaps[Isabelle / Typst]) #h(1fr) #text(size: 9pt)[Formal mathematics]
      #v(-4pt) #line(length: 100%, stroke: .55pt + teal)],
    numbering: "1")
  set text(font: "Libertinus Serif", size: 11.5pt, fill: rgb("#152933"), lang: "en")
  set par(justify:true, leading:.62em)
  set heading(numbering: "1.")
  show math.equation: it => context {
    if target() != "html" {it}
    else if it.block {html.frame(it)}
    else {html.elem("span", html.frame(it))}
  }
  show heading: set text(fill: teal)
  show link: set text(fill: teal)
  if title != none {
    context if target() == "html" {html.elem("h1",title)}
      else {block(below: 8pt, text(size: 24pt, weight: "bold", title))}
  }
  if subtitle != none {block(emph(subtitle))}
  body
}
