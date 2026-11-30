#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The explicit `Agda.Primitive` import, and the two option guards that make it
# safe to accept.  Checked against real `agda` 2.9.0.
#
#   scripts/prim-import-oracle.sh [path-to-ragda]
#
# # What this suite is guarding
#
# `agda_cli::pipeline`'s `certifiable_decl` refused **every** import whose
# module name started with `Agda.Primitive`.  The reason was real: the implicit
# `open import Agda.Primitive using (…)` that `importPrimitives`
# (`ConcreteToAbstract.hs:1594`) prepends to every file builds its using-list
# from the options —
#
#     [ "Prop" | isPropEnabled ] ++ [ "Set" ] ++ [ "SSet" | isTwoLevelEnabled ]
#
# — so without `--prop` the name `Prop` is simply not in scope and a use of it
# is `NotInScope`.  A file that writes the import *itself* gets all of them
# whatever the options say, and then the only thing standing between it and a
# `Prop`-sorted postulate under `--no-prop` is `univChecks`
# (`Rules/Application.hs:1614`), which was not ported.
#
# So the shape of this suite is: **every row is one `.body` compiled twice**,
# once after `opts-on.inc` (`--prop --two-level`) and once after
# `opts-off.inc` (`--no-prop --no-two-level`).  The option pragma is the only
# difference between the two halves, which is what makes a row like
#
#     PropType                 ok    no
#
# mean something: `Prop` in type position is legal with the option and must be
# refused without it.  A port that simply accepted the import would read
# WRONG-ACCEPT in the second column; the port as it stood before this suite
# existed reads OVER-REJECT in *both*, because the import never got past the
# front end.
#
# # Why the `ok` column is not decoration
#
# The cheap wrong implementation here is the blanket refusal that was there
# before, and an all-`Rej` suite cannot see it.  `SetType`, `SetOmega`,
# `LevelKit` and `Renaming` are `ok ok`: `Set` has no arm in `univChecks` and
# must not grow one, `Setω` and the level kit are reachable through no other
# route than this import, and `Renaming` is the `~/cubical` spelling
# (`Cubical/Core/Primitives.agda:28`) with `Set` renamed to `Type` — including
# the suffixed `Type₁`, which only resolves if `canHaveSuffixTest`'s
# stand-in (`ScopeM::sort_names`) recorded the *canonical* `Agda.Primitive.Set`
# rather than the written spelling.
#
# # The fibrancy rows, and why they are in this suite at all
#
# Lifting the import refusal sent five `test/Fail` cases to exit 0.  Two of
# them — `Issue4951a` and `Issue4951b` — were not about the import: they are
# `checkSortOfSplitVar`'s **fibrant** arm, `whenM isTwoLevelEnabled
# checkFibrantSplit` (`Rules/LHS.hs:2091`), which was unported and which the
# refusal had merely been keeping out of reach.  The four lines of
# `FibrantSplitStrict.body` reproduce it with **no `Agda.Primitive` import
# needed at all** — `SSet` is in the implicit using-list as soon as
# `isTwoLevelEnabled` — and this build exited 0 on them while `agda` 2.9.0
# gives `[SortOfSplitVarError]`.  That was a standing wrong accept, not one
# this change introduced, and `agda_tc::rules::lhs::check_fibrant_split` closes
# it.  The rows:
#
#   * `FibrantSplitStrict` / `FibrantSplitOmega` — fibrant type, strict target.
#     The `Univ UType` and `Inf UType` rows of the fibrancy table.
#   * `CoFibrantTelStrict` — target fibrant, but a *strict binder in Δ₂*.  A
#     port that checked `checkIsFibrant target` and skipped `loop tel` accepts
#     this and nothing else in the suite notices.
#   * `StrictSplitStrict` — splitting on a type that is already strict is
#     unrestricted (`Just USSet{} -> return ()`).  A port that refused whenever
#     *either* side was strict fails here.
#   * `FibrantSplitOk` / `CoFibrantTelOk` — the must-not-over-reject controls.
#     A blanket refusal of every split under `--two-level` passes every `Rej`
#     row above and fails these two.
#
# # The `Agda.Primitive.Cubical` rows
#
# `standalone/` is not twinned: those five carry their own option headers
# because `--cubical` is what they are about.  `Agda.Primitive.Cubical` is a
# *different module* from `Agda.Primitive` — it exports no fibrant sort at all,
# only `IUniv`, `I`, `IsOne`, `Partial` and the interval primitives — and it is
# **still refused**.  What that buys, measured case by case with the refusal
# lifted:
#
#   * `RejSplitInterval`   `Fail/NoSplitInterval`  `[SplitError.NotADatatype]`
#   * `RejCopyConstrainedPrim` `Fail/Issue2446`    `[TriedToCopyConstrainedPrim]`
#   * `RejPartialLhsFibrancy`  `Fail/Issue8440`    `[SortOfSplitVarError]`
#
# All three exited **0** without the refusal.  `RejCubicalNoOption` is the row
# that costs nothing: without a `--cubical` option `agda` 2.9.0 rejects the
# import itself, `[CoInfectiveImport]`, so refusing is the same verdict.
# **The three are ported and the refusal is out**, so `AccCubicalOption`
# passes and `KNOWN_OVER_REJECT` is empty.  The rest of this paragraph is the
# history.  `AccCubicalOption` was the price: `agda` accepts it and this build did not.
# It is named in `KNOWN_OVER_REJECT` so the suite records the standing
# refusal instead of failing on it — and so that the day the three errors above
# are ported and the refusal comes out, this row turns green on its own and the
# allowlist entry becomes the thing that fails.
#
# # Verifying this suite is a must-fail, in both directions
#
# Both stubs were run.
#
#   * Delete the body of `agda_tc::rules::term::univ_checks` (`Ok(())` for
#     every `Univ`): the `off` column of `PropType`, `PropLevelArg`,
#     `PropTerm`, `PropOmega`, `SSetType`, `SSetOmega` and `SSetTerm` flips to
#     **WRONG-ACCEPT**.
#   * Make it refuse for every `Univ` including `UType`: `SetType`, `SetOmega`,
#     `LevelKit`, `Renaming`, `FibrantSplitOk` and `CoFibrantTelOk` read
#     **OVER-REJECT** in both columns.
#   * Make `check_fibrant_split` return `Ok(())` immediately: the `on` column
#     of `FibrantSplitStrict`, `FibrantSplitOmega` and `CoFibrantTelStrict`
#     flips to **WRONG-ACCEPT**.
#   * Make it refuse whenever `two_level_enabled()`: `FibrantSplitOk`,
#     `CoFibrantTelOk` and `StrictSplitStrict` read **OVER-REJECT**.
#   * Put `Agda.Primitive` back in the `certifiable_decl` refusal: every
#     `ok` cell in the suite reads **OVER-REJECT**.
#
# Every non-PASS verdict fails this suite, over-rejection included, except the
# rows named in `KNOWN_OVER_REJECT`.  `AGDA-MISMATCH` is reported **ahead of**
# OVER-REJECT: if real `agda` disagrees with `expect.tsv` then the fixture is
# what is wrong, and that must not be read as the port being behind.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/prim-import-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

# Rows this build is expected to over-reject, with the reason.  An
# over-rejection NOT on this list fails the suite; a row on this list that
# stops over-rejecting is reported so the entry can be removed.
KNOWN_OVER_REJECT=""

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  for v in On Off; do
    case "$v" in
      On)  inc="$src/opts-on.inc"  ;;
      Off) inc="$src/opts-off.inc" ;;
    esac
    { cat "$inc"
      printf 'module %s%s where\n\n' "$stem" "$v"
      cat "$b"
    } > "$work/$stem$v.agda"
  done
done
cp "$src"/standalone/*.agda "$work/"

fail=0
run_pair() {  # $1 = file stem, $2 = want (ok|no)
  local stem="$1" want="$2" f="$work/$1.agda" ra rr ok_a ok_r verdict
  if [[ ! -f "$f" ]]; then
    printf '%-26s MISSING\n' "$stem"; fail=1; return
  fi
  rm -rf "$work/_build"
  # No `-i $agdarepo/src/data/lib/prim` for `agda`: it collides with agda's own
  # bundled `prim` and every case dies on `AmbiguousTopLevelModuleName`, which
  # is a rejection for the wrong reason.  `ragda` does need it.
  agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  rm -rf "$work/_build"
  "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "$ok_r" != "$want" && "$verdict" != "AGDA-MISMATCH" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  if [[ " $KNOWN_OVER_REJECT " == *" $stem "* ]]; then
    case "$verdict" in
      OVER-REJECT) [[ $rr -eq 86 ]] && verdict="KNOWN-OVER-REJECT" ;;
      PASS)        verdict="PASS (remove from KNOWN_OVER_REJECT)"; fail=1 ;;
    esac
  fi
  case "$verdict" in
    PASS|KNOWN-OVER-REJECT) ;;
    *) fail=1 ;;
  esac
  printf '%-26s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
}

while read -r stem want_on want_off; do
  [[ -z "${stem:-}" || "${stem:0:1}" == "#" ]] && continue
  run_pair "${stem}On"  "$want_on"
  run_pair "${stem}Off" "$want_off"
done < "$src/expect.tsv"

# The standalone `Agda.Primitive.Cubical` rows: named `Acc*`/`Rej*`, no twin.
for f in "$src"/standalone/*.agda; do
  stem="$(basename "$f" .agda)"
  case "$stem" in
    Acc*) run_pair "$stem" ok ;;
    Rej*) run_pair "$stem" no ;;
  esac
done
exit $fail
