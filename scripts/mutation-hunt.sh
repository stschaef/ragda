#!/usr/bin/env bash
# Mutation-based wrong-accept hunt over newly accepted Succeed cases.
#
#   scripts/mutation-hunt.sh NEW.succeed.tsv OLD.succeed.tsv [MAX_PER_CASE] [JOBS]
#
# The cases are the `test/Succeed` files ragda exits 0 on in NEW and did not in
# OLD (both `scripts/sweep-corpora.sh` outputs).  Each is a place where a
# recent port made ragda accept, so each is a place a wrong accept could hide.
# `scripts/mutation-hunt/mutate.pl` derives up to MAX_PER_CASE (default 5)
# *false variants* per case — kinds and rationale in its header — and each
# variant is run through ragda and, **only if ragda accepts it**, through the
# reference `agda` 2.9.0 (under `MemoryMax=10G`).  A variant agda rejects and
# ragda accepts is a candidate wrong accept: `FINDING`.  A variant both accept
# is `BOTH-ACCEPT` (the mutation happened to be harmless) and is reported so
# the kind's hit rate is visible; ragda rejecting is `RAGDA-REJECTS` and costs
# no agda time.
#
# Output: target/mutation-hunt/<stamp>/results.tsv
#   case  variant  kind  ragda_exit  agda_exit  verdict  description
# plus the variant files themselves under .../work/<case>/<variant>/.
#
# A case importing a sibling module of test/Succeed gets symlinks to those
# siblings in each variant directory (the variant cannot sit beside its
# original: two files for one module name is `AmbiguousTopLevelModuleName`).
# `.lagda*` cases are skipped.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${RAGDA:-$here/target/release/ragda}"
succ="$agda_repo/test/Succeed"
prim="$agda_repo/src/data/lib/prim"

if [[ "${1:-}" == --one ]]; then
  # Worker: $2 = case basename (X.agda), $3 = out root, $4 = max.
  b="$2"; out="$3"; max="$4"
  stem="${b%.agda}"
  w="$out/work/$stem"
  mkdir -p "$w"
  flags=""
  if [[ -f "$succ/$stem.flags" ]]; then
    flags=$(tr -s '[:space:]' '\n' < "$succ/$stem.flags" | awk '
      $0 == "+RTS" { rts = 1; next } $0 == "-RTS" { rts = 0; next }
      rts == 1 { next } NF { print }' | tr '\n' ' ')
  fi
  # Top-level components of imported modules that live beside the case.
  sibs=$(grep -oE '^[[:space:]]*(open[[:space:]]+)?import[[:space:]]+[^[:space:]]+' "$succ/$b" \
          | awk '{print $NF}' | cut -d. -f1 | sort -u)
  perl "$here/scripts/mutation-hunt/mutate.pl" "$succ/$b" "$w" "$max" |
  while IFS=$'\t' read -r v desc; do
    vd="$w/$v"
    for s in $sibs; do
      [[ "$s" == "$stem" ]] && continue
      [[ -e "$succ/$s.agda" ]] && ln -sf "$succ/$s.agda" "$vd/$s.agda"
      [[ -d "$succ/$s" ]] && ln -sfn "$succ/$s" "$vd/$s"
    done
    kind="${v%-*}"
    # shellcheck disable=SC2086
    # brief rule 4: every ad-hoc ragda run is capped at 4G.
    ( cd "$agda_repo" && timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -- \
        "$ragda" --ignore-interfaces --no-write-interfaces \
        -i "$prim" -i "$agda_repo/test" -i "$vd" "$vd/$b" $flags ) > "$vd/ragda.out" 2>&1
    r=$?
    a=-
    if [[ $r -eq 0 ]]; then
      # shellcheck disable=SC2086
      ( cd "$agda_repo" && timeout 300 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
          agda --ignore-interfaces --no-default-libraries \
          -i "$agda_repo/test" -i "$vd" "$vd/$b" $flags ) > "$vd/agda.out" 2>&1
      a=$?
      # 120 is agda's internal error (`__IMPOSSIBLE__`), and 124 the timeout:
      # neither is a semantic rejection, so they are reported apart.
      if [[ $a -eq 0 ]]; then verdict=BOTH-ACCEPT
      elif [[ $a -eq 120 ]]; then verdict=AGDA-CRASH
      elif [[ $a -eq 124 ]]; then verdict=AGDA-TIMEOUT
      else verdict=FINDING; fi
    else
      verdict=RAGDA-REJECTS
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$stem" "$v" "$kind" "$r" "$a" "$verdict" "$desc"
  done
  exit 0
fi

new="${1:?usage: $0 NEW.succeed.tsv OLD.succeed.tsv [MAX] [JOBS]}"
old="${2:?usage}"
max="${3:-5}"
# Sequential by default: the machine is shared (brief rule 4).
jobs="${4:-1}"
stamp="$(date +%Y%m%d-%H%M%S)"
out="$here/target/mutation-hunt/$stamp"
mkdir -p "$out/work"

awk -F'\t' '$1==0 {print $2}' "$old" | sort -u > "$out/old0"
awk -F'\t' '$1==0 {print $2}' "$new" | sort -u > "$out/new0"
comm -13 "$out/old0" "$out/new0" | grep -E '\.agda$' > "$out/cases"
echo "cases: $(wc -l < "$out/cases")  max/case: $max  jobs: $jobs  out: $out" >&2

xargs -P "$jobs" -I{} "$here/scripts/mutation-hunt.sh" --one {} "$out" "$max" \
  < "$out/cases" > "$out/results.tsv"

echo "--- variants by kind and verdict" >&2
awk -F'\t' '{c[$3" "$6]++; k[$3]++} END {for (x in c) print "  " x, c[x]; for (x in k) print "  total " x, k[x]}' \
  "$out/results.tsv" | sort >&2
echo "--- findings" >&2
awk -F'\t' '$6=="FINDING"' "$out/results.tsv" >&2
echo "$out"
