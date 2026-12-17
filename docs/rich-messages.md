# Rich messages (`--rich-messages`)

ragda's info buffer and error messages are agda 2.9.0's, byte for byte, by
default. The switch `--rich-messages` turns on a richer info buffer for
editors that ask for it. Everything on this page is ragda-only, and nothing
on it happens without the switch.

## The switch

`--rich-messages` is a program argument, given with the frontend:

```
ragda --interaction --rich-messages
```

It is not an Agda option. It cannot go in an `OPTIONS` pragma or in the
option list of `Cmd_load`, and it does not change interfaces or their
fingerprint. Checked modules are reused either way. The setting holds for
the whole process. Batch runs and `--interaction-json` accept it too. They
show the extra lines of a mismatch (section 2) without annotations. Only
the Emacs protocol (`--interaction`) carries annotations. Like every annotation of the info buffer, the regions are
only sent when the info buffer is highlighted (`wantBufferHighlighting`, so
not under `--colour=never`).

## How annotations travel

Nothing new on the wire. Each `agda2-info-action` carries its regions after
the text, as agda's does:

```
(agda2-info-action "*Goal type etc.*" "Goal: P (suc n)\n…" nil
  '(0 5 (section) t "Goal")
  '(6 7 (postulate) nil nil ("/path/Goals.agda" . 211))
  …)
```

Each region is `(start end (atoms…) token-based note definition-site)`:

* `start`, `end`: character offsets into the text, 0-based, end exclusive.
  These are characters, not bytes; the Emacs mode adds 1 for buffer
  positions.
* `atoms`: the aspects, lower case, as in file highlighting (`keyword`,
  `symbol`, `number`, `string`, `hole`, `bound`, `generalizable`,
  `function`, `inductiveconstructor`, `coinductiveconstructor`, `datatype`,
  `record`, `field`, `postulate`, `primitive`, `module`, `macro`,
  `unsolvedmeta`, `operator`, …). Under `--rich-messages` there are two
  more, listed below.
* `token-based`: `t` or `nil`.
* `note`: a string, or absent/`nil`.
* `definition-site`: `("file" . position)`, a 1-based character position in
  that file, or absent. That is the click target.

Overlapping regions are merged, as agda merges them (the `RangeMap` of
`linNode`). A name inside a mismatch region comes out as one region with
both atoms, e.g. `(mismatch postulate)`.

## 1. Full highlighting of terms

Off, agda prints every defined name in a term as a `function`, metas
`_n` plainly and `?n` with only the `?` as a `symbol`. Context entry names
are not annotated. On:

| What | Atoms | Definition site |
|---|---|---|
| defined name | its real kind from the signature (`defnToNameKind`): `function`, `inductiveconstructor`/`coinductiveconstructor`, `datatype`, `record`, `field`, `postulate`, `primitive`, `macro`, `generalizable`; plus `operator` when printed as an operator | the definition |
| bound variable | `bound` | the binder, when the variable has one (a variable bound inside the printed term itself has none) |
| context entry name (`x : A` in a goal's context) | `bound` | the binder |
| interaction point `?n` | `hole`, the whole `?n` | none |
| named meta `_n`, `_A_n` | `unsolvedmeta` | none |
| keywords, symbols, numbers, strings | `keyword`, `symbol`, `number`, `string` (agda's own) | none |

Where agda attaches a definition site this port does not know (a name read
back from an interface that lost it), the default mode refuses the buffer.
Rich mode shows the buffer and drops only that click target. Where a name is
reachable both as itself and through a renaming, rich mode links to the
definition itself.

## 2. Pinpointed type mismatches

This applies to `[UnequalTerms]` and `[UnequalTypes]` (the "The terms X and Y
are not equal", "The types X and Y are not equal" and "The type X is not a
subtype of Y" messages). agda's message comes first and is unchanged,
including its "because:" explanation. After it, before the "when checking
…" line, come:

```
Expected: <right-hand side>
Actual:   <left-hand side>
They differ in <where>.
```

* The two sides are the terms agda's message prints, as printed. They are
  compared after the same reduction the message used, never re-normalised.
  Following agda's convention, the left-hand side of the comparison
  (`compareTerm`/`leqType`) is the one the checker has (`Actual`) and the
  right-hand side the one it needs (`Expected`).
* **`mismatch`** (new atom): the first differing subterms. Starting at the
  top, a node is opened only when both sides have the same shape there:
  the same application head with the same number and visibility of
  arguments, the same operator, the same kind of function arrow, or the same
  binders. The first child whose printed text differs is followed. Where the
  shapes disagree, that whole node is the mismatch. Parentheses are looked
  through. The atom is on both sides: in agda's two lines and in the
  `Expected`/`Actual` lines.
* `Expected:` and `Actual:` carry `section` regions with notes `"Expected"`
  and `"Actual"`.
* The `They differ in …` line is there only when the search went inside a
  term, i.e. when heads agreed and an argument differed. It names each step
  from the outside in, joined by `, in `. The steps are
  `argument N of f`, `hidden argument N of f`, `the hidden argument x of f`
  (a named one), `argument N of _+_` (operators), `the domain of the
  function type`, `the codomain of the function type`, and `the type of x y`
  (a binder group).
* If the two sides print the same, or marking would change the text, the
  lines are left out.

Example (`k : (F A (Nat → B) → Nat) → F A (Nat → A) → Nat; k f x = f x`):

```
…/Mismatch2.agda:12.11-12: error: [UnequalTypes]
The types
  A
and
  B
are not equal
Expected: B
Actual:   A
when checking that the expression x has type F A (Nat → B)
```

with `(mismatch postulate)` on each `A` and `B` above, and
`(section) t "Expected"` / `"Actual"` on the labels.

Example where agda reports whole terms:

```
The terms
  idh {x = ⦃ x = x₁ : A ⦄ → B x₁}
and
  idh {x = (x₁ : A) → B x₁}
are not equal at type Set, because:
  the mismatched terms are function types; one takes an instance
  argument, while the other takes a visible argument.
Expected: idh {x = (x₁ : A) → B x₁}
Actual:   idh {x = ⦃ x = x₁ : A ⦄ → B x₁}
They differ in the hidden argument x of idh.
when checking that the expression x has type idh
```

The function types inside the braces carry `mismatch`.

## 3. Sections

**`section`** (new atom) marks a section header. The note is the section's
name. A section runs from its header to the next header, or to the end of
the buffer. Headers are never inside other regions. Headers:

* agda's delimiter lines, `———— Name ————…` (four em dashes, a space, the
  name, a space, em dashes): `Context`, `Constraints`, `Boundary (wanted)`,
  `Boundary (actual)`, `Error`, `Errors`, `Warnings`, and any other. The
  whole line is the region; the note is `Name`.
* The labels `Goal:`, `Have:` and `Elaborates to:` at the start of a line;
  the region is the label with its colon, the note `Goal`, `Have`,
  `Elaborates to`.
* `*All Goals*` gets a line of its own, `———— Goals ————…` (note `Goals`),
  above the goals and metas when there are any. This is the one header that
  agda does not print. The goals block is otherwise agda's.
* In error messages, `Expected:` and `Actual:` (above).

Example, `C-c C-.` on `{! snd p !}`:

```
Goal: P (suc (suc n))                    '(0 5 (section) t "Goal")
Have: P (plus n (suc zero))              '(22 27 (section) t "Have")
———— Context ——————————————————————————  '(… (section) t "Context")
p : Pair Nat (P (plus n (suc zero)))
v : Vec Nat (suc n)
n : Nat
```

### Duplicate constraints

In a `———— Constraints` section and in the `*Constraints*` buffer, a
constraint whose lines (text and regions) repeat an earlier one is dropped.
An entry is a line that does not start with a space, together with the
indented lines after it.

### Module prefixes

Rich mode qualifies names exactly as agda does. agda already prints the
shortest name that is unambiguous in scope (`lookupQName`), so there is
nothing to drop without guessing.

## Summary of new atoms

| Atom | Where | Note |
|---|---|---|
| `mismatch` | first differing subterms of a type mismatch | none |
| `section` | section headers | the section's name |

Both are only ever in info buffers, never in a file's highlighting.
