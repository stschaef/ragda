#!/usr/bin/env bash
# Which definitions are aliases, and so never auto-inlined, against real
# `agda` 2.9.0.
#
#   scripts/alias-inline-oracle.sh [ONLY=<substring>]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH (the case is misnamed) is checked first and is a failure, as
# is WRONG-ACCEPT and OVER-REJECT.
#
# `isAlias cs t` (Rules/Def.hs:148) tests `isMeta (unEl t)` on the type as
# stored (`instantiateDef` instantiates no meta), so a `where` helper whose
# signature elaborates to a meta-headed type, e.g. `m : ⟨ x ⟩` under an
# instance-overloaded `⟨_⟩` (`_inst .⟨_⟩ x`), is checked by `checkAlias`,
# which never runs `autoInline`.  Under `--auto-inline` the difference is
# visible in the parent's elaborated body, read back by reflection
# (`AliasInlineBase.headIs`): AccAliasMetaHeadNotInlined /
# RejAliasMetaHeadInlined, with the plain-signature control
# AccPlainSigInlined / RejPlainSigNotInlined.  ragda instantiated the type
# first, took the ordinary path and inlined such helpers; on TypeTopology
# that changed the elaborated proof terms enough to make conversion of a
# module-application copy against its original blow up (Ordinals
# BuraliForti: 5 s in agda, > 900 s here).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/alias-inline-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  if [ -n "${ONLY:-}" ] && [[ "$n" != *"$ONLY"* ]]; then continue; fi
  if [ -n "${SKIP_AGDA:-}" ]; then a=$([ $want = ok ] && echo 0 || echo 1); else
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  fi
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    timeout 300 "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
rm -f "$cases"/*.agdai
rm -rf "$cases"/_build
exit $bad
