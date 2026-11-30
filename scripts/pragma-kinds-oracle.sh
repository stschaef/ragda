#!/usr/bin/env bash
# Pragmas the certificate gate (agda-cli pipeline::certifiable_decl) lets
# through although this build does not act on them in full, and the argument
# for each, row by row.  Acc* must exit 0 under both ragda and agda 2.9.0,
# Rej* non-zero under both, and AGDA-MISMATCH is reported first.
#
# WARNING_ON_USAGE / WARNING_ON_IMPORT (ConcreteToAbstract.hs:3253, :3266):
# their only effect is a later UserWarning, which is benign, so fatal only
# under -Werror, which ragda never honours (RejWarnOnUsageWerror).  The
# resolveName that CAN fail is ported (RejWarnOnUsageAmbiguous).  The
# Acc/Rej twins (T true / T false) show the file is still checked.
#
# POLARITY (Rules/Decl.hs:673-721): sets a postulate's defArgOccurrences and
# defPolarity.  Without it they are [] — Mixed / Invariant for every argument,
# the least permissive values — so ignoring the pragma can only reject more:
# RejNoPolarityPositivity and RejNoPolarityNonvariant pin that ragda's
# defaults are those (if they were not, the bug would be there with or
# without the pragma).  Its failure modes are ported: MultiplePolarityPragmas
# (RejPolarityMultiple, in the nicifier's fixitiesAndPolarities) and
# SafeFlagPolarity (RejPolaritySafe).  The pragma itself is ported
# (rules::decl::check_axiom_), so AccPolarityPositivity and
# AccPolarityNonvariant, where agda accepts BECAUSE of it, now pass; see also
# scripts/positivity-norm-oracle.sh.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/pragma-kinds-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad
