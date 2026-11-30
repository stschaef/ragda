#!/usr/bin/env bash
# Irrelevance/modality rejection paths, differential against agda 2.9.0.
#
#   scripts/irrelevance-oracle.sh [cases-dir]
#
# Acc* must exit 0 under agda; ragda must exit 0, or 86 if the row is listed
# in KNOWN_AUDIT (the accept-path certification audit refuses it, e.g. "a
# modality or lock attribute on a field", crates/agda-cli/src/pipeline.rs) --
# but never 42, which is the wrong reject the row guards.  Rej* must be
# rejected by agda, and ragda must exit 42 with the SAME error tag: an 86 on a
# Rej row is reported AUDIT-MASKED (the check itself let it through and only
# the audit stopped it), which counts as a failure.  AGDA-MISMATCH first.
#
# AccIrrProjDef is Succeed/Issue939's shape (Rules/LHS.hs:1002, checkLHS's
# updateModality: the rhs of an irrelevant copattern is checked in an
# irrelevant context).
#
# AccIrrFunWhere is Succeed/Issue3627's shape; it and the AccIrrDef*/
# AccIrrExtLam*/AccIrrWithParent rows exercise applyModalityToContextFunBody
# (Monad/Modality.hs:233, Rules/Def.hs:282): an irrelevant definition's body
# gets the irrelevant *judgement* but, without --irrelevant-projections, an
# undivided context -- RejIrrDefIrrParam / RejIrrExtLamParam are the twins
# that a divided context would wrongly accept.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
. "$here/lib/agda-cache.sh"
cases="${1:-$here/irrelevance-oracle/cases}"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_AUDIT="${KNOWN_AUDIT:- }"
cap() { systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=$1 -p CPUWeight=50 -- "${@:2}"; }
tag() { grep -o -m1 'error: \[[A-Za-z0-9.]*\]' "$1" | sed 's/error: //'; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  cap 10G agda --ignore-interfaces --no-write-interfaces --no-default-libraries -i "$cases" "$f" >"$tmp/a" 2>&1; a=$?
  cap 4G "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >"$tmp/r" 2>&1; r=$?
  at="$(tag "$tmp/a")"; rt="$(tag "$tmp/r")"
  av=$([ $a -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_AUDIT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$want" = ok ]; then
    if [ $r -eq 0 ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
    elif [ $r -eq 0 ]; then verdict=PASS
    elif [ $r -eq 86 ] && [ $known -eq 1 ]; then verdict=KNOWN-OVER-REJECT
    else verdict=OVER-REJECT; bad=1
    fi
  else
    if [ $r -eq 0 ]; then verdict=WRONG-ACCEPT; bad=1
    elif [ $r -eq 86 ]; then verdict=AUDIT-MASKED; bad=1
    elif [ "$rt" != "$at" ]; then verdict=TAG-MISMATCH; bad=1
    else verdict=PASS
    fi
  fi
  printf "%-26s want=%-2s agda=%3s %-24s ragda=%3s %-24s %s\n" "$n" "$want" "$a" "$at" "$r" "$rt" "$verdict"
done
exit $bad
