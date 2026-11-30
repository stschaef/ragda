#!/usr/bin/env bash
# The oracle-row diff of scripts/gate.sh.  Not meant to be run by hand.
#
#   oracle-rows.sh normalise <raw-dir> <out-dir>
#     copies <raw-dir>/*.out to <out-dir>/, with mktemp paths replaced by
#     <MKTEMP> so that two runs' outputs compare equal;
#   oracle-rows.sh diff <out-dir> [<baseline-out-dir>]
#     prints the non-PASS rows of <out-dir> against the baseline's.
#
# Why: an oracle passes the gate if it exits 0, and many oracles exit 0 on an
# OVER-REJECT row, because some rows are documented over-rejects.  So a NEW
# over-reject (a regression guard going from PASS to 86) passed silently.
# This diffs every oracle's non-PASS rows against the baseline, as the
# Succeed sweep diff does for cases.
#
# A row is a line of an oracle's output.  Its status words are its
# upper-case tokens (PASS, OVER-REJECT, WRONG-ACCEPT, AGDA-MISMATCH,
# KNOWN-OVER-REJECT, REFUSED, MISSING BODY, ...).  The formats differ from
# oracle to oracle (status last, status first, "SELFTEST FAIL ..."), so the
# rule is deliberately wide, and fails closed: a line is NON-PASS if it has
# a status word that is not PASS, not PASS-* (PASS-AGDA-STALE,
# PASS-AGDA-NOT-RUN), and not one of the few upper-case words below that are
# not statuses.  Any hyphenated upper-case word counts, so a status a new
# oracle invents is caught without editing this list.
#
# A row's key is <oracle> plus the line's first token that is not a status
# word (the row name in every format in use).  Rows are compared as
# multisets of keys, so an over-reject whose exit code moves (86 -> 42) is
# not reported as new, and a key whose non-PASS count grows is.
#
# Output of diff (always all of them, in this order):
#   ORACLE-ROWS-WRONG-ACCEPT: <oracle>: <row>     one line per row, any
#     WRONG-ACCEPT token (also CHECKER-WRONG-ACCEPT, WRONG-ACCEPT-DIRECTION),
#     baseline or not;
#   with a baseline directory that has saved outputs:
#     ORACLE-ROWS-NEW-NONPASS: <n>  then "  <oracle>: <row>" per new row
#     ORACLE-ROWS-FIXED: <n>        then "  <oracle>: <row>" per fixed row
#   with a baseline directory that has none:
#     ORACLE-ROWS-NO-BASELINE <dir>
#   and, when the gate must fail:
#     ORACLE-ROWS-GATE-FAILED: <reason>
# Exit 1 when the gate must fail (a WRONG-ACCEPT row, a new non-PASS row, or
# a named baseline with no saved oracle outputs), else 0.
set -uo pipefail
mode="${1:?usage: oracle-rows.sh normalise <raw> <out> | diff <out> [<base>]}"

case "$mode" in
normalise)
  raw="$2"; out="$3"
  rm -rf "$out"; mkdir -p "$out"
  t="${TMPDIR:-/tmp}"; t="${t%/}"
  for f in "$raw"/*.out; do
    [[ -e "$f" ]] || continue
    # mktemp's names: tmp.XXXXXXXXXX, or a template's <prefix>.XXXXXX, under
    # $TMPDIR or /tmp.  The prefix is taken literally (no regex chars).
    awk -v T="$t" '
      { line = $0; out = ""
        while (1) {
          i = index(line, T "/"); j = index(line, "/tmp/")
          if (i == 0 && j == 0) break
          if (i == 0 || (j > 0 && j < i)) { p = j; pl = 5 } else { p = i; pl = length(T) + 1 }
          rest = substr(line, p + pl)
          if (match(rest, /^[A-Za-z0-9_+.-]*\.[A-Za-z0-9]{6,}/)) {
            out = out substr(line, 1, p - 1) "<MKTEMP>"; line = substr(rest, RLENGTH + 1)
          } else { out = out substr(line, 1, p + pl - 1); line = rest }
        }
        # A mktemp dir inside a mktemp dir (lib/oracle-one.sh gives each
        # oracle its own TMPDIR) is one <MKTEMP>, as it was before.
        s = out line; gsub(/(<MKTEMP>)+/, "<MKTEMP>", s); print s }' "$f" > "$out/$(basename "$f")"
  done
  ;;
diff)
  cur="$2"; base="${3:-}"
  files=("$cur"/*.out); [[ -e "${files[0]}" ]] || files=()
  bfiles=(); [[ -n "$base" ]] && bfiles=("$base"/*.out)
  [[ ${#bfiles[@]} == 0 || -e "${bfiles[0]}" ]] || bfiles=()
  if [[ -z "$base" ]]; then base_state=none
  elif [[ ${#bfiles[@]} == 0 ]]; then base_state=missing
  else base_state=present; fi
  if [[ ${#files[@]} == 0 ]]; then
    echo "ORACLE-ROWS-GATE-FAILED: no oracle outputs in $cur"; exit 1
  fi
  # side=b / side=c between the file operands tag each file baseline/current
  # (an empty .out file has no FNR == 1, so files are not counted).
  awk -v BS="$base_state" -v BD="${3:-}" '
    BEGIN {
      # Upper-case words in oracle output that are not row statuses.
      benign["DISCRIMINATE"]
      # Single (unhyphenated) words that are statuses; any hyphenated one is.
      split("FAIL FAILED FAILS MISSING MISMATCH REFUSED BAD WRONG ERROR SELFTEST TIMEOUT PANIC CRASH STALE UNSOUND LOST XFAIL KILLED", w, " ")
      for (k in w) single[w[k]]
    }
    function strip(t) { gsub(/^[(\[{<"'\''`]+|[)\]}>:,;.!"'\''`]+$/, "", t); return t }
    function statusish(t) { return t ~ /^[A-Z][A-Z0-9]*(-[A-Z0-9]+)*$/ && length(t) >= 3 }
    function nonpass(t) {
      if (!statusish(t) || t == "PASS" || t ~ /^PASS-/ || (t in benign)) return 0
      return t ~ /-/ || (t in single)
    }
    {
      nm = FILENAME; sub(/.*\//, "", nm); sub(/\.out$/, "", nm)
      if (side == "b") basefile[nm]
      n = split($0, tok, /[ \t]+/); np = 0; wa = 0; key = ""
      for (k = 1; k <= n; k++) {
        t = strip(tok[k]); if (t == "") continue
        if (nonpass(t)) { np = 1; if (t ~ /WRONG-ACCEPT/) wa = 1 }
        if (key == "" && !statusish(t)) key = t
      }
      # Every baseline row name, PASS or not: a row the baseline did not have
      # at all is a new row, not a regression.
      if (side == "b" && key != "") baserow[nm SUBSEP key]
      if (!np) next
      line = $0; gsub(/[ \t]+/, " ", line); sub(/^ /, "", line); sub(/ $/, "", line)
      if (key == "") key = line
      if (side == "c" && wa) wrong[++nwa] = nm ": " line
      K = nm SUBSEP key
      cnt[side, K]++; keys[K]
      rows[side, K, cnt[side, K]] = line
      lines[side, K, line]
    }
    END {
      fail = ""
      for (i = 1; i <= nwa; i++) print "ORACLE-ROWS-WRONG-ACCEPT: " wrong[i]
      if (nwa) fail = fail " " nwa " WRONG-ACCEPT row(s);"
      if (BS == "missing") {
        print "ORACLE-ROWS-NO-BASELINE " BD
        fail = fail " baseline " BD " has no saved oracle outputs;"
      } else if (BS == "present") {
        for (K in keys) {
          c = cnt["c", K] + 0; b = cnt["b", K] + 0
          split(K, kk, SUBSEP)
          if (c > b) { added = 0
            for (i = 1; i <= c; i++) if (!(("b", K, rows["c", K, i]) in lines)) {
              # A whole oracle absent from the baseline arrives with its
              # documented KNOWN-OVER-REJECT rows: those are new rows, not
              # regressions, and they refuse (never accept).  Reported, not
              # failed.  The same holds for a new ROW of an old oracle (a row
              # name absent from the baseline output of that oracle, PASS or
              # not) that arrives documented.  Any other status, or a row the
              # baseline had (a PASS relabelled known is a regression), is a
              # NEW row and fails the gate.
              if ((!(kk[1] in basefile) || !(K in baserow)) && rows["c", K, i] ~ /KNOWN-OVER-REJECT/ && rows["c", K, i] !~ /WRONG-ACCEPT/) {
                knownl[++nk] = kk[1] ": " rows["c", K, i]; added = 1; continue }
              newl[++nn] = kk[1] ": " rows["c", K, i]; added = 1 }
            # the count grew but every line repeats a baseline line
            if (!added) newl[++nn] = kk[1] ": " rows["c", K, 1] "  (x" c ", baseline x" b ")"
          }
          if (b > c) { added = 0
            for (i = 1; i <= b; i++) if (!(("c", K, rows["b", K, i]) in lines)) {
              fixl[++nf] = kk[1] ": " rows["b", K, i]; added = 1 }
            if (!added) fixl[++nf] = kk[1] ": " rows["b", K, 1] "  (x" c ", baseline x" b ")"
          }
        }
        print "ORACLE-ROWS-NEW-NONPASS: " nn + 0; fflush()
        for (i = 1; i <= nn; i++) print "  " newl[i] | "sort"
        close("sort")
        print "ORACLE-ROWS-NEW-ORACLE-KNOWN: " nk + 0; fflush()
        for (i = 1; i <= nk; i++) print "  " knownl[i] | "sort"
        close("sort")
        print "ORACLE-ROWS-FIXED: " nf + 0; fflush()
        for (i = 1; i <= nf; i++) print "  " fixl[i] | "sort"
        close("sort")
        if (nn) fail = fail " " nn " NEW non-PASS oracle row(s) against the baseline;"
      }
      if (fail != "") { print "ORACLE-ROWS-GATE-FAILED:" fail; exit 1 }
    }' side=b "${bfiles[@]}" side=c "${files[@]}"
  ;;
*) echo "oracle-rows.sh: unknown mode $mode" >&2; exit 2 ;;
esac
