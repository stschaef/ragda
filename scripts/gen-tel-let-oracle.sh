#!/usr/bin/env bash
# A `let` in a GENERALISING module telescope (Generalize.hs:171-230
# generalizeTelescope: the let-bindings, #3470, and the anonymous modules a
# module application in the telescope creates, #6770/#6916, carried from
# Γ (r : R) Θ to Γ Δ Θρ).  The copies such a module application makes stay
# abstracted over the generalisation record r; a use after the telescope
# sees r through ρ.
#
# Values are pinned by refl on neutral arguments, so a copy applied to the
# wrong variable is a WRONG-ACCEPT and not an error.  GTLBase.agda and
# TopGenLet.agda are helpers (not rows).  Acc* must exit 0 under both ragda
# and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is reported first.
#
# Rows:
# * AccGenLetOpen / RejGenLetOpenValue, RejGenLetOpenType, RejGenLetOpenInner:
#   `(open R l)` with l generalised, used in the body and from outside.
# * {Acc,Rej}GenLetRecord: a record opened in the telescope, a generalised
#   variable further on (stdlib Data.Tree.AVL.Indexed.Relation.Unary.Any.
#   Properties.Singleton).
# * {Acc,Rej}GenLetPlain: a plain `let` whose value mentions the generalised
#   variable.
# * {Acc,Rej}TopGenLet: the same in a top-level module, the module
#   application at the head of the telescope.
# * RejTopGenLetBinderFirst: a binder before it; agda 2.9.0 dies with an
#   internal error (exit 120), ragda refuses (86).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/gen-tel-let-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
agda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"
}
ragda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G "$ragda" "$@"
}
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda_run --ignore-interfaces --no-write-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  ragda_run --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad
