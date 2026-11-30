#!/usr/bin/env bash
# What an imported module's check reads from its *current module*, and what
# it must not see of the other modules checked earlier in the same process.
#
# ragda checks the whole import cone in one TCState, through its own
# declaration walk (agda-cli typecheck.rs seed_decls) rather than
# checkSection; until 280b8e20 that walk gave every imported declaration no
# current module at all.  The readers of envCurrentModule in agda-tc are:
# isAccessibleDef (abstract; see abstract-block-oracle's *Import* rows),
# InstanceArguments.hs etaExpand's record-module test (*RecordInstance*),
# Reflection tcFreshName (AccImpFreshName), the COMPILE/OVERLAP pragma
# "useless" tests, ensureNoNamedWhereInRefinedContext, getModuleFreeVars and
# the LetApply free-variable count (both 0 at a parameterless top level), and
# generalisation's fresh-name module (a name only).  The rest of the rows
# probe the cross-module state the brief asked about that is *not* keyed on
# the current module: private names, opaque blocks, instances, pattern
# synonyms and REWRITE rules of a module that was checked earlier in the
# process but is not imported by the module that tries to use it.
#
# Each row is a Main that imports helpers under cases/Lib/ (in order), so the
# helpers are checked as modules of the cone, never as the main module.
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/import-module-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-30s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad
