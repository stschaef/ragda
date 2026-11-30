#!/usr/bin/env bash
# `module M = R {{...}}` and `open R {{...}}`, checked against real `agda` 2.9.0.
#
#   scripts/recmod-instance-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* may differ -- this port
# rejects a great deal at 86 (`unimplemented`) where `agda` gives 42 -- because
# the question is what is *accepted*, not how it is worded.
#
# # What is under test
#
# `Rules/Decl.hs`'s `checkSectionApplication'` at `A.RecordModuleInstance`
# (2.9.0, line 1119).  It is *not* instance search: it takes the record
# module's section, turns its **last** entry -- the record value `r : R Γ` --
# into an instance binder named `r` (`instFinal`, #3463), makes that the new
# module's own telescope, and copies every projection applied to it.  Each
# later *use* of a copied name then carries an instance metavariable, which
# `instance_arguments::find_instance` solves.
#
# The refusal this suite replaced named `TypeChecking/InstanceArguments.hs` as
# the missing piece.  That module is ported now, and it was never what this
# rule needed anyway.
#
# # Why an oracle and not `cargo test`
#
# Every failure mode here is silent.  A build that left the record value a
# *visible* binder produces well-typed definitions of something else; one that
# dropped the `{{...}}` modifier -- which this repository has already been
# wrong about once, for `open R {{…}}` -- produces a module whose names are in
# scope with the wrong arity; one that dropped the import directive on the
# `open` brings names into scope that `agda` does not.  None of those raises a
# diagnostic.  The only instrument that sees them is a file whose acceptance
# *depends* on the right binding, run against a binary that gets it right.
#
# So `Prelude.agda` defines
#
#     T : Bool → Set ;  T true = Yes ;  T false = No
#
# and every record under test is `C (b : Bool) (A : Set)` with a field
# `p : A → T b`.  Which instance is found *fixes* `b`, so a wrong choice lands
# the application in `No` and the file is rejected -- an accept/reject flip,
# not a type error that would have fired either way.
#
# The discriminator is deliberately read off the instance's **parameter** and
# not off its field's value.  Reducing a *copied* projection does not work in
# this build at all -- `module M = C CD` followed by `M.p x` fails to reduce
# where `C.p CD x` succeeds, which is a separate, pre-existing defect and has
# nothing to do with `{{...}}` -- so a value-level discriminator would have
# measured that instead of this.
#
# # The rows, in pairs
#
# | `Acc` | `Rej` | what one token apart proves |
# |---|---|---|
# | `AccOpenInstance` | `RejFalseInstance` | which instance was found decides the type: `true` vs `false` in the only candidate |
# | `AccRightInstance` | `RejWrongInstance` | the candidate is chosen by type, not by position |
# | `AccOpenInstance` | `RejNoInstance` | the binder is an *instance* one: a non-`instance` definition cannot fill it, and nothing eta-expands it |
# | `AccNamedInstanceArg` | `RejWrongInstanceArgName` | the inserted binder is named `r` (#3463) |
# | `AccUsing` | `RejUsingHidesOther` | the import directive on the `open` is **applied**, not merely parsed |
# | `AccThreeParams` | -- | `instFinal` rewrites the **last** section entry, not a fixed index |
# | `AccModuleMacro` | `RejModuleNotParameterised` | the `module M = R {{...}}` spelling, and `[ModuleArityMismatch]` on a saturated copy |
# | `AccDisambiguatedByResult` | `RejAmbiguousInstance` | candidates are *checked*, and a real tie is an error rather than "take the first" |
#
# An all-`Rej` suite here would be passed by a blanket refusal, which is what
# was in the tree before; that is why more than half the rows are `Acc`.
#
# Two of the rows are named from a measurement that contradicted the name they
# were written with, and the AGDA-MISMATCH verdict is what caught both:
# `AccDisambiguatedByResult` was a `Rej` until `agda` accepted it, and
# `RejAmbiguousInstance` needed `Yes` to be a *data* type -- with the `record
# Unit` it first had, eta makes two distinct instances definitionally equal and
# `agda` accepts.
#
# # Must-fail check
#
# Stub `inst_final` out (return its argument unchanged) and rebuild: the record
# value stays a visible binder, and `AccOpenInstance`, `AccRightInstance`,
# `AccThreeParams`, `AccNamedInstanceArg`, `AccModuleMacro`, `AccUsing` and
# `AccDisambiguatedByResult` all flip to OVER-REJECT.  The `Rej` rows stay `no`
# -- a visible binder is not supplied either -- which is the point of pairing
# them.  Re-instating it turns the seven back green.
#
# # What this feature is worth, measured at `port/parser-reconciliation`
# # 8e34fa2
#
# Baseline built from that tip's `crates/` into a private `CARGO_TARGET_DIR`;
# the change is three commits on top of it.  `scripts/score.sh`, cold:
#
#   Succeed  350 -> 355     Fail  795 -> 802     TOTAL  1159 -> 1171
#
# **+12 gained, 0 lost**, by name.  `scripts/sweep-corpora.sh`:
#
#   Fail     exit 0    2 ->   2   (Issue2723, Issue4723 — both agda-parity)
#            exit 42 890 -> 900
#   Succeed  exit 0  365 -> 370
#            exit 42 223 -> 239
#
# 22 `Succeed` cases move, 5 to exit 0 and 17 from 86 to 42.  Exactly one moves
# the other way, `Issue1915` 42 -> 86, and that is the `instance`-record-field
# refusal: a rejection either way, now the honest kind.  Nothing anywhere moves
# from exit 0 to non-zero.
#
# `Agda/Builtin/From{Nat,Neg,String}.agda` were blocked on precisely this
# refusal and are no longer: all three now stop at the *termination* post-pass
# (`Agda.Builtin.Nat._+_` calls itself and `Agda.Termination.TermCheck` is
# unported), which is a different and pre-existing gap.
#
# # The `-i` asymmetry, which has cost measurements before
#
# `ragda` needs `-i $AGDA_REFERENCE_REPO/src/data/lib/prim`; real `agda` must
# **not** be given it, or it dies on `AmbiguousTopLevelModuleName` against its
# own bundled `prim` and its exit code stops meaning anything.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/recmod-instance-oracle/cases"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src"/*.agda "$work/"

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  case "$stem" in Acc*|Rej*) ;; *) continue ;; esac
  rm -rf "$work/_build"
  agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  rm -rf "$work/_build"
  "$ragda" --ignore-interfaces --no-write-interfaces \
    -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  # `AGDA-MISMATCH` is decided *after* the two below and overwrites them, on
  # purpose: if real `agda` disagrees with a case's own name then the case is
  # wrong, and it must be read as this suite's bug rather than as the port
  # being behind.  A suite that cannot tell those apart is not an oracle.
  if [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-28s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail
