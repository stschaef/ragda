# Parse-error positions: where we still differ from Agda

Measured 2026-09-11 on `port/parser-reconciliation`, over all 4827 `.agda`
files in `~/agda/test`, with `ragda --dump-cst`.

## The state

| | |
|---|---|
| parse successfully | **4728** |
| fail to parse | 102 |
| of those, in `test/Fail` (where failing is the point) | **91** |
| in `test/Succeed` (genuine bugs) | **5** |
| other suites | 6 |

Of the 91 `Fail` cases:

| | |
|---|---|
| golden `.err` also expects a parse/lex error | **89** |
| our error **tag** matches the golden | **89** |
| our **position and tag** both match the golden exactly | **51** |
| same tag and message, different position | **38** |
| golden expects a non-parse error (we reject too early) | 2 |

So we reject the same programs for the same reason in 89 of 91 cases, and in
51 we are byte-identical. The open issue is a *position* difference in 38.

## The cause of the 38: LALR lookahead

Worked example, `test/Fail/InvalidNamePartBar.agda`:

```
test = forall _|_ → Set
123456789012345678901234
```

| | |
|---|---|
| golden | `1.19: error: [ParseError]` |
| ours | `1.15: error: [ParseError]` |
| message | identical, byte for byte |

Column 15 is the start of `_|_`; column 19 is the `→`.

Both implementations raise the error "at the current position", and both use
a faithful port of the same validator — `mkValidName` returns
`Either String Name` and the caller positions it (`mkName'` is
`either parseError return $ mkValidName …`; ours is `mk_valid_name` plus
`parse_error`). The divergence is not in the check, it is in what "current"
means:

* Upstream is **LALR**. `Id : id {% mkName $1 }` is a *reduction*, and Happy
  has already read the following token as lookahead before it reduces. The
  parser's current position is therefore the token *after* the name — the
  `→` at 1.19.
* Ours is **recursive descent**. `mk_name_` runs immediately after consuming
  the identifier, before the next token is read, so the current position is
  still the name itself — 1.15.

Arguably ours points at the better token. It is still a conformance
divergence, because `test/Fail` compares the rendered error byte for byte.

## Fixing it

The shape of the fix is to make the error carry the position of the *next*
token rather than the current one, for the productions where upstream raises
the error from a reduction. That is not a blanket change: for errors upstream
raises from a *shift* the current position is already right, and 51 cases
prove we agree there.

So the work is: for each of the 38, identify whether upstream raises from a
reduce or a shift, and only for the reduces peek one token before raising.
`Parser::peek` already exists and is side-effect-free.

Do not "fix" this by globally shifting error positions forward — that would
break the 51 that currently match.

## The other four

* **2 `Fail` cases whose golden expects a non-parse error.** We reject at
  parse time where Agda gets further. These are real bugs: we are rejecting
  something Agda accepts at this stage.
* **5 `Succeed` cases**, three distinct constructs: `let … in` inside an
  expression (`Lambda.agda`, `Issue427.agda`), record syntax
  (`Issue3200.agda`, `RecordWhere.agda`), and `RecordUpdateSyntax.agda`.

Those seven are worth more than the 38: they are cases where we and Agda
disagree about *whether* a program parses, not about where to point.
