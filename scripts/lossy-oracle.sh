#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# `--lossy-unification` (upstream's *first-order approximation*), checked
# against real `agda` 2.9.0.
#
#   scripts/lossy-oracle.sh [path-to-ragda]
#
# Every case is run **twice on the same file**, once with the flag and once
# without, because that is the only way to attribute an answer to the flag
# rather than to the rest of the type checker.  A row is `PASS` when both
# binaries agree with the expected verdict; `AGDA-MISMATCH` -- reported ahead
# of `RAGDA-FAIL`, so that a case *I* wrote wrong is reported as my error and
# not as the port being behind -- means real `agda` disagreed with what the
# table says it does.
#
# # Why an oracle and not just `cargo test`
#
# `--lossy-unification` switches on a heuristic **that solves metas**, and
# upstream says in as many words that it "may solve metas in a way that is not
# unique".  A wrongly-solved meta almost always still yields a well-typed
# term, so the only way to see the difference is to *use* the solution.  Every
# case below routes the disputed meta `?b` through
#
#     T true = Unit ; T false = Empty
#
# or through whether `?b` is left unsolved at all, so that the verdict changes
# with the answer and not merely with the amount of work done.
#
# # The cases that must FAIL are the point
#
# `Leak` is the soundness case.  Its first-order attempt solves `?b := true`
# and *then* fails on the next argument, so the attempt has to be undone --
# upstream's `orelse` is `catchError`, which restores the whole `TCState`, and
# `conversion::lossy` uses `monad::base::try_speculative`, which is the same
# thing over the undo journal.  Without that rollback `?b := true` survives
# into the fallback, `m true true` reduces to `true`, and the file is
# accepted.  This was measured, not argued: building this port with the
# `try_speculative` call replaced by a bare `.is_ok()` makes
# `ragda --lossy-unification` exit **0** on `Leak`, where `agda` exits 42.
#
# `Pick` is the which-solution case, and it is also the *reverse* flag flip:
# `agda` 2.9.0 **accepts** it without `--lossy-unification` and **rejects** it
# with, because the approximation commits `?b := false` before `unit : T ?b`
# can ask for `true`.  A port that ignored the flag would pass `Approx`'s
# `plain` row and fail here.
#
# `EtaLazy` / `EtaLazyAcc` are about *which pairs the approximation is ever
# offered*.  It keys on the unreduced heads of the two terms, so the reducer
# has to leave arguments in the form upstream leaves them in.  A clause that
# matches on an eta-record constructor does not reduce its argument upstream
# (`CompiledClause/Match.hs:100-113`: the argument is replaced by its
# projections), so `h (mk ?b)` is `P (mk ?b .snd)` and not `P (f ?b)`.  With
# the machine forcing the argument first, `ragda --lossy-unification` exited
# **0** on `EtaLazy` (the forced `f ?b` is a same-head pair with `f true`, and
# the shortcut commits `?b := true`) where `agda` exits 42, and it rejected
# `EtaLazyAcc`, where the shortcut `agda` takes goes through `mk`.  That was
# the wrong accept on the argument of ccl's
# `UniversalElementᴰ→Representationᵁᴰ` and the wrong reject of its module.
#
# # The layout
#
# `bodies/X.body` is spliced onto `prelude.inc` to make a single-file
# `X.agda`, as in `scripts/lhs-unify-oracle.sh`: this port does not typecheck
# imports the way a multi-file case would need, so a two-file test would
# measure the wrong thing.
#
# Reference `agda` is run **without** `-i ~/agda/src/data/lib/prim` --- that
# include collides with its own bundled prim --- while `ragda` needs it.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/lossy-oracle"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { printf 'module %s where\n\n' "$stem"; cat "$src/prelude.inc"; printf '\n'; cat "$b"; } \
    > "$work/$stem.agda"
done

# name  mode(plain|lossy)  want(ok|no)
#
# `want` is what BOTH binaries must answer.  Where a row's `plain` and `lossy`
# entries differ, that difference *is* the evidence that the flag is honoured.
cases='
Approx    plain  no
Approx    lossy  ok
Leak      plain  no
Leak      lossy  no
Pick      plain  ok
Pick      lossy  no
PickUnit  plain  ok
PickUnit  lossy  ok
Nonvar    plain  no
Nonvar    lossy  ok
LiftLevel plain  ok
LiftLevel lossy  ok
LiftLevelRej plain  no
LiftLevelRej lossy  no
EtaLazy   plain  no
EtaLazy   lossy  no
EtaLazyAcc plain  no
EtaLazyAcc lossy  ok
'

fail=0
over=0
while read -r stem mode want; do
  [ -z "${stem:-}" ] && continue
  f="$work/$stem.agda"
  flag=""
  [ "$mode" = lossy ] && flag="--lossy-unification"

  rm -rf "$work/_build"
  agda --no-libraries $flag -i "$work" "$f" >/dev/null 2>&1; ra=$?
  rm -rf "$work/_build"
  "$ragda" $flag -i "$agda_repo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?

  ok_a=$([ $ra -eq 0 ] && echo ok || echo no)
  ok_r=$([ $rr -eq 0 ] && echo ok || echo no)
  verdict=PASS
  # AGDA-MISMATCH first: if the reference disagrees with the table, the table
  # is wrong, and calling that a port failure would blame the port for my
  # mistake.  Three agents' own bad cases have been caught by this ordering.
  if [ "$ok_a" != "$want" ]; then
    verdict="AGDA-MISMATCH"; fail=1
  elif [ "$ok_r" = ok ] && [ "$want" = no ]; then
    # ragda accepted what `agda` rejects.  The unrecoverable outcome; fatal.
    verdict="WRONG-ACCEPT"; fail=1
  elif [ "$ok_r" != "$want" ]; then
    # ragda rejected what `agda` accepts.  Costly but safe, and on this suite
    # it is *not* about this flag: see OVER-REJECT below.  Non-fatal.
    verdict="OVER-REJECT"; over=$((over+1))
  fi
  printf '%-10s %-6s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$mode" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done <<EOF
$cases
EOF

# No OVER-REJECT is expected any more, and the count is pinned.
#
# `Pick plain` and `PickUnit plain` (the flag **off**) used to be the two
# expected ones: this build parked `f ?b = true` for ever, because nothing
# here solved `?b` from it the way `agda`'s solver does.  That solver is
# `useInjectivity` (`TypeChecking/Injectivity.hs`, now `crate::injectivity`):
# `f` is constructor-headed, so `f ?b = true` inverts to the one clause with
# head `true`.  With the flag on, the approximation still decides `?b` up
# front; both modes now reach `agda`'s verdict.
#
# An over-rejection appearing here means something regressed, so the count is
# pinned rather than merely tolerated.
expected_over=0
if [ "$over" -ne "$expected_over" ]; then
  printf '\nOVER-REJECT count is %d, expected %d -- see the note in this script.\n' \
    "$over" "$expected_over"
  fail=1
fi
exit $fail
