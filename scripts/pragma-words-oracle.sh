#!/usr/bin/env bash
# The short pragma options `-v` and `-W` (`Options/Base.hs:1507`, `:1817`),
# which crate::pragma used to drop as "not a --long word", making every file
# carrying one uncertifiable.  Acc* must exit 0 under both ragda and agda
# 2.9.0, Rej* non-zero under both, and AGDA-MISMATCH is reported first.
#
# -v changes only what is printed (AccVerbose/RejVerbose: the T true / T false
# twin shows the file is still checked), EXCEPT at the two __CRASH_WHEN__
# sites (Debug.hs:423), where the exact level makes agda die with an internal
# error: RejVerboseCrash (the key), RejVerboseCrashPrefix (inherited through
# `tc`), AccVerboseNearCrash (999: exact match only) and
# AccVerboseCrashOverridden (a deeper `tc.proj:5` takes it away).  `tail` is
# projection-like, so the guarded code runs.
#
# -W changes only what is printed unless the run ends with -Werror
# (Warnings.hs:152 `if wError && enabled`): AccWarnWords/RejWarnWords are the
# twin; in RejWerrorSplit, -Werror in an earlier pragma makes the unknown
# name's WarningProblem fatal.  (With both in ONE pragma agda 2.9.0 exits 0,
# so that shape is not a Rej row; ragda refuses it, 86, which is safe.)
# RejNoTermination and
# RejIgnoreUnsolved show that -Wno/-Wignore cannot switch off an
# errorWarnings member.
#
# The reference agda is built with -f debug (agda --version), which is what
# makes the crash rows real.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/pragma-words-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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
