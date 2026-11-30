#!/usr/bin/env bash
# -v settings that reach a __CRASH_WHEN__ (TypeChecking/Monad/Debug.hs:423),
# which the reference binary (built with -f debug) obeys.  ragda refuses (86)
# exactly where a crash point runs (agda_tc PragmaOptions::crash_proj_like /
# crash_iapply_confluence, set from agda-cli options::crash_when_sites), and
# nowhere else: tc.cover.iapply.confluence.crash sits under
# checkIApplyConfluence_'s cubicalOption test (IApplyConfluence.hs:45-52).
#
# A ragda run that is killed or times out (status >= 124) is KILLED, never a
# pass.  Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under
# both; AGDA-MISMATCH is reported first.
#
# Rows:
# * RejIApplyCrashCubical: --cubical, agda crashes (120); ragda refuses.
# * AccIApplyCrashNotCubical: the crash point unreachable
#   (Succeed/CheckIApplyConfluenceOnlyWhenCubical).
# Must-fail: honouring the setting whatever the module's --cubical makes
# RejIApplyCrashCubical WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/crash-when-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
agda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"
}
ragda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=1G timeout 60 "$ragda" "$@"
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
  elif [ $r -ge 124 ]; then verdict=KILLED; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad
