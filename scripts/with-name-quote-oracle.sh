#!/usr/bin/env bash
# Quoting a reference to a generated with-function (`with-<i>`, `-rewrite<i>`):
# it is an ordinary `def` (Quote.hs:288-291), and `primShowQName` prints the
# name `withFunctionName` gave it, `s ++ show i` for the fresh NameId i
# (ConcreteToAbstract.hs:3532), minted before the with-clauses are scope
# checked (ConcreteToAbstract.hs:3594-3596).
#
# Acc* must exit 0 under both agda 2.9.0 and ragda, Rej* non-zero under both;
# AGDA-MISMATCH, WRONG-ACCEPT and OVER-REJECT all fail the suite.
#
#   scripts/with-name-quote-oracle.sh [path-to-ragda]
#
# Rows (cases/WithNames.agda is their shared import, not a row):
#   AccWithNameQuote       the names of six with-functions of an imported
#       module (several clauses, a where block, nested with, a parameterised
#       module, rewrite, with-in, a record module) and of one of this module
#   RejWithNameQuoteLate   not the numbers they get when named after their
#       clauses
#   RejWithNameQuoteHere   the same for the local one
#
# Must-fail: see the commit that adds each row.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/with-name-quote-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/Acc*.agda "$work"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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
