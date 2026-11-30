#!/usr/bin/env bash
# stDisambiguatedNames, as warnUnusedImports reads it, against agda 2.9.0.
#
#   scripts/disambiguated-names-oracle.sh [path-to-ragda]
#
# Each row is a module opening two modules that both export a constructor
# `c`.  agda counts an overloaded occurrence as a use of the alternative the
# type checker recorded (`storeDisambiguatedName`), or of every alternative
# when none was recorded (`warnUnusedImports`, Syntax/Scope/UnusedImports.hs).
# A row passes when ragda's exit code and its `UnusedImports` lines equal
# agda's.  A disambiguation recorded inside an attempt the checker rolls back
# must not survive the rollback (the map is journaled with the rest of
# TCState): `InstCandidateAttempt` is the row for that, a use of `c` only
# reached through instance candidates; agda records nothing and warns
# nothing.  ragda refuses that module today (its unsolved metas under
# --allow-unsolved-metas), so it is a documented over-reject.
set -uo pipefail
KNOWN_OVER_REJECT=" InstCandidateAttempt "
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
ragda="${1:-$root/target/release/ragda}"
case "$ragda" in /*) ;; *) ragda="$root/$ragda" ;; esac
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
bad=0

printf 'module A where\ndata D : Set where\n  c : D\n' > "$tmp/A.agda"
printf 'module B where\ndata E : Set where\n  c : E\n' > "$tmp/B.agda"

row() { # $1 = name, body on stdin
  local n=$1
  { printf '{-# OPTIONS -WUnusedImports %s #-}\nmodule %s where\nopen import A\nopen import B\n' "${2:-}" "$n"; cat; } > "$tmp/$n.agda"
  rm -rf "$tmp/_build"
  (cd "$tmp" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- \
     timeout 120 agda --ignore-interfaces --no-libraries "$n.agda" > "$n.a" 2>&1); local ar=$?
  rm -rf "$tmp/_build"
  (cd "$tmp" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G -- \
     timeout 60 "$ragda" --ignore-interfaces --no-write-interfaces -i "$prim" -i "$tmp" --no-libraries "$n.agda" > "$n.r" 2>&1); local rr=$?
  local aw rw
  aw="$(grep -A1 'UnusedImports' "$tmp/$n.a" | sort -u)"
  rw="$(grep -A1 'UnusedImports' "$tmp/$n.r" | sort -u)"
  local res
  if [ "$rr" = 86 ]; then
    if [[ "$KNOWN_OVER_REJECT" == *" $n "* ]]; then res=KNOWN-OVER-REJECT; else res="OVER-REJECT"; bad=1; fi
  elif [ "$ar" = "$rr" ] && [ "$aw" = "$rw" ]; then
    res=PASS
    [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && { res=KNOWN-NOW-PASSES; bad=1; }
  else
    res="MISMATCH (agda $ar, ragda $rr)"; bad=1
  fi
  printf '%-24s %s\n' "$n" "$res"
}

# AccDecided: decideOn records A.c, so B is redundant.
row AccDecided <<'EOF'
x : D
x = c
EOF

# AccBoth: both alternatives recorded at their own occurrences.
row AccBoth <<'EOF'
x : D
x = c
y : E
y = c
EOF

# AccPattern: the LHS disambiguation records B.c.
row AccPattern <<'EOF'
f : E → E
f c = c
EOF

# InstCandidateAttempt: `c`'s target is solved only inside instance
# candidates, each of which fails; agda keeps no disambiguation and counts
# both alternatives used (no warning).
row InstCandidateAttempt --allow-unsolved-metas <<'EOF'
postulate
  F : Set → Set
  G : Set → Set
  instance
    i1 : {{_ : G D}} → F D
    i2 : {{_ : G E}} → F E

g : {X : Set} {{_ : F X}} → X → Set
g _ = D

test : Set
test = g c
EOF

exit $bad
