#!/usr/bin/env bash
# Which unsolved warning names the rejection.  Upstream reports
# UnsolvedInteractionMetas / UnsolvedMetaVariables / UnsolvedConstraints
# together at the end of the module, in range order (getAllUnsolvedWarnings,
# Pretty/Warning.hs:983; Ord TCWarning, Monad/Base.hs:5583).  Every row is a
# rejection under agda 2.9.0; ragda must reject too, and when it names a tag
# it must be agda's first one (otherwise WRONG-REASON).  A row listed in
# KNOWN_OVER_REJECT may instead be refused (86), printing KNOWN-OVER-REJECT.
# (Empty since the batch path records meta ranges.)
#
# RejMetaThenStuckAbsurd: the open meta comes first -> [UnsolvedMetaVariables].
#   agda-cli's vetted IsEmpty path used to say [UnsolvedConstraints] here.
# RejStuckAbsurdThenMeta: the stuck absurd clause comes first.
# RejStuckAbsurdOnly: no meta at all.
# RejAbsurdThenLaterMeta: IsEmpty's range is the absurd pattern's.
# Rej{AmbiguousInstanceThenMeta,MetaThenAmbiguousInstance}: an ambiguous
#   instance (FindInstance, ranged by its meta) before / after an open `_`.
# Rej{HiddenBeforeInstance,InstanceBeforeHidden}SameLine: an inserted hidden
#   argument's meta (CheckArguments' range) and an ambiguous instance on one
#   line, in both orders.
# RejHiddenAfterArgThenInstance: the hidden argument is inserted after an
#   explicit one (CheckArguments' sFun grows by each argument).
#
# Run under ragda.slice, e.g.
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- scripts/unsolved-order-oracle.sh
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/unsolved-order-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  aout="$(agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" 2>&1)"; a=$?
  rout="$("$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" 2>&1)"; r=$?
  at="$(grep -o 'error: \[[^]]*\]' <<<"$aout" | head -1)"
  rt="$(grep -o 'error: \[[^]]*\]' <<<"$rout" | head -1)"
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ $a -eq 0 ] || [ -z "$at" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ $r -eq 0 ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $r -eq 42 ] && [ "$rt" = "$at" ]; then verdict=PASS
  elif [ $r -eq 42 ]; then verdict=WRONG-REASON; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-26s agda=%3s %-28s ragda=%3s %-28s %s\n" "$n" "$a" "$at" "$r" "$rt" "$verdict"
done
exit $bad
