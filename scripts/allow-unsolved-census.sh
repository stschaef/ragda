#!/usr/bin/env bash
# usage: scripts/allow-unsolved-census.sh <ragda> <listfile>
# agda 2.9.0 prints nothing for unsolved items under --allow-unsolved-metas
# (conformWarningsToOption drops unsolvedWarnings), so agda is run on a copy
# with the flag removed and the module renamed AUX_<case>; its unsolved
# warnings then list every item.  ragda runs on the original, with the flag,
# dumping its end-of-run items.  Ranges compared as line.col only.
R=$1; list=$2
d="${OUT:-$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)/target/allow-unsolved-census}"
# Both arguments are absolute paths (the script cds to ~/agda).  Run under ragda.slice (it runs agda):
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- scripts/allow-unsolved-census.sh $PWD/target/release/ragda $PWD/scripts/allow-unsolved-census.txt
mkdir -p $d/src
cd "${AGDA_REFERENCE_REPO:-$HOME/agda}"
while read c; do
  f=$(ls test/Succeed/$c.agda test/Succeed/$c.lagda* 2>/dev/null | head -1)
  ext=${f#test/Succeed/$c}
  fl=""; [ -f test/Succeed/$c.flags ] && fl=$(tr -s '[:space:]' '\n' < test/Succeed/$c.flags | awk '$0=="+RTS"{r=1;next} $0=="-RTS"{r=0;next} r==1{next} NF{print}' | tr '\n' ' ')
  RAGDA_UNSOLVED_DUMP=1 timeout 60 $R --ignore-interfaces --no-write-interfaces -i src/data/lib/prim -i test -i test/Succeed $f $fl > $d/$c.ragda 2>&1; re=$?
  aux=$d/src/AUX_$c$ext
  sed -e 's/--allow-unsolved-metas//g' -e "s/^module $c\b/module AUX_$c/" $f > $aux
  afl=$(sed 's/--allow-unsolved-metas//g' <<<"$fl")
  timeout 120 agda --ignore-interfaces --no-write-interfaces -i $d/src -i test -i test/Succeed $aux $afl > $d/$c.agda 2>&1; ae=$?
  { grep '^UNSOLVED meta ' $d/$c.ragda | grep -F "/$c$ext:" | awk '{print "meta", $3}';
    grep '^UNSOLVED ip ' $d/$c.ragda | grep -F "/$c$ext:" | awk '{print "ip", $3}';
    grep -c '^UNSOLVED constraint ' $d/$c.ragda | awk '{print "constraints", $1}'; } \
    | sed -E 's%^(meta|ip) .*:%\1 %' | sort -u > $d/$c.r.set
  awk '
    /^warning: -W\[no\]/ {sec=""}
    /Unsolved metas at the following locations:/ {sec="meta"; next}
    /Unsolved interaction metas at the following locations:/ {sec="ip"; next}
    /Failed to solve the following constraints:/ {sec="c"; k++; next}
    sec=="meta" && /^  / {print "meta", $1; next}
    sec=="ip" && /^  / {print "ip", $1; next}
    sec=="c" && /^  [^ ]/ {n[k]++; next}
    !/^ / {sec=""}
    END {m=0; for (i in n) if (n[i]>m) m=n[i]; print "constraints", m}
  ' $d/$c.agda | sed -E 's%^(meta|ip) .*:%\1 %' | sort -u > $d/$c.a.set
  if cmp -s $d/$c.r.set $d/$c.a.set; then v=MATCH; else v=DIFF; fi
  at=$(grep -o 'error: \[[^]]*\]' $d/$c.agda | sort -u | tr '\n' ' ')
  pp=$(grep -c "^UNSOLVED constraint-unblock-postponed" $d/$c.ragda); echo "$v ragda=$re agda=$ae postponedUnBlock=$pp $c :: agda-tags: $at"
done < $list
