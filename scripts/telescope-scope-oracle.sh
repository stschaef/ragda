#!/usr/bin/env bash
# Scope of `open`/`let`/module macros under binders and in module telescopes
# (ConcreteToAbstract.hs localToAbstract = localScope, :483; Pi :989, Let :999,
# Lam :809, let-function arguments :1835; scopeCheckNiceModule's
# splitModuleTelescope/checkWrappedModules, :1324-1366, issues #1299/#7440).
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  The error tag of each side is printed;
# TAG-DIFF on a Rej row is reported but is not a soundness failure.
#
# Rows:
# * RejLetOpenLeak{,Pi,Lam,LetFun}: a name brought in by a `let open M a`, a
#   `(open M a)` in a Pi or lambda telescope, or a let-function body must not
#   be in scope after it (agda NotInScope).  RejLetOpenLeak exited 0 before
#   the localScope fix (the leaked copy resolved and typechecked).
# * AccLetOpenTwice / RejLetOpenAmbig: an outer `open M X` plus a let-local
#   `open M Y` is ambiguous inside the let and fine outside it.
# * RejModTelOpenLeak, RejModTelMacroLeak, RejAnonModTelLeak: an `(open M)`
#   or `(let module F = M)` in a (possibly anonymous) module telescope does
#   not reach the parent scope.  AccModTelDupF: two modules each with
#   `(let module F = A)` (Issue1299).
# * {Acc,Rej}ModTelParams: the wrapper modules carry exactly the parameters
#   before each `let` (Issue7440): a copy applied to the wrong parameters is
#   a different `P` index, so a wrong wrapper turns Rej into WRONG-ACCEPT.
# * {Acc,Rej}ModTelOpaque: `unfolding` of a copy made in a module telescope
#   (Issue6745); without the copy's canonical name the body is not unfolded.
# * {Acc,Rej}TopTel*: module macros in the middle of a TOP-LEVEL module's
#   telescope, which gets no wrappers (topLevel calls scopeCheckModule
#   directly, :1567): checkLetBinding's A.LetApply (Rules/Term.hs:2086)
#   abstracts each copy over the binders before its let.  TopTelBase,
#   TopTelLib, TopTelRec and TopTelRecBase are helpers (the parameterised
#   top-level modules the rows import and apply).  AccTopTelParams' check₃
#   pins 2.9.0's behaviour for a name re-exported from such a module.
#   {Acc,Rej}TopTelWith, RejTopTelWithClause (helpers TopTelWith,
#   TopTelWithBase): two such copies used from clauses with patterns, a
#   with-clause, and a with-clause of a `where` function.
# * Rej{Record,Data}TelOpen: no let in a record or data telescope.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
. "$here/lib/agda-cache.sh"
cases="$here/telescope-scope-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
agda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"
}
ragda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G "$ragda" "$@"
}
tag() { grep -o 'error: \[[A-Za-z]*\]' | head -1 | sed 's/error: //'; }
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  ao=$(agda_run --ignore-interfaces --no-write-interfaces --no-default-libraries -i "$cases" "$f" 2>&1); a=$?
  ro=$(ragda_run --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" 2>&1); r=$?
  at=$(tag <<<"$ao"); rt=$(tag <<<"$ro")
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
    [ "$want" = no ] && [ "$at" != "$rt" ] && verdict="PASS TAG-DIFF"
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-22s want=%-2s agda=%-2s (%3s %-16s) ragda=%-2s (%3s %-16s)  %s\n" \
    "$n" "$want" "$av" "$a" "$at" "$rv" "$r" "$rt" "$verdict"
done
exit $bad
