#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Eta-record case trees: `Agda.TypeChecking.RecordPatterns.translateCompiledClauses`,
# checked against real `agda` 2.9.0.
#
#   scripts/eta-record-oracle.sh [path-to-ragda]
#
# # The layout, and why it is not the usual `Acc*`/`Rej*` one
#
# Every case body in `eta-record-oracle/bodies/*.body` is spliced onto
# `prelude.inc` **twice**: once after `records-eta.inc` and once after
# `records-noeta.inc`.  Those two files are the same record declarations,
# differing only by `no-eta-equality` + `pattern` on each record
# (`diff` them: three two-line insertions and a comment header).  So every row
# in this suite is a twin pair built from *the same body*, and the eta
# declaration is the only thing that differs.
#
# That is deliberate, and it is the whole point of the suite.  The change this
# oracle guards makes reduction *succeed* where it used to get stuck, which
# turns rejections into acceptances -- the dangerous direction.  A row that only
# said "this is accepted with eta" would be passed by an implementation that
# eta-expands everything, including `no-eta-equality` records, which is a wrong
# accept.  `expect.tsv` names both halves, so `Neutral` reads
#
#     Neutral   ok   no
#
# -- accepted at an eta record, refused at the no-eta twin -- and an
# implementation that ignores the eta flag fails the second column.
#
# `pattern` is on the no-eta records because `patternMatchingAllowed` refuses to
# split on a `NoEta CopatternMatching` record's constructor at all; without it
# every no-eta row would be refused before the case tree was ever built and the
# `no` column would prove nothing.
#
# # What the rows are for
#
# * `Neutral` is the defect.  A neutral (variable) record scrutinee never
#   becomes a `Con` application, so a case tree whose only branch is a
#   constructor branch for `mk` is stuck; `f p` does not reduce and
#   `f p == one p` is refused where `agda` accepts it.  At a record with eta
#   every value *is* `mk (one p) (two p)` definitionally, so upstream replaces
#   that branch with an `etaBranch` which matches anything.
# * `NeutralWrongField` / `NeutralSecond` / `NeutralSecondWrong` are the
#   field-order discriminators, from both sides.  `f` takes the first field and
#   `g` the second, so a case tree that bound the fields backwards swaps all
#   four verdicts, and one that expanded to a constant spine passes one pair and
#   fails the other.
# * `Direct` / `DirectWrong` reduce through the *constructor* branch and must
#   keep doing so under both settings.  `Direct` is not decoration: the first
#   implementation of this change regressed it from 0 to 42, because the
#   reducer's `eta_expand` built `Def one [Apply v]` -- the projection applied
#   as a function -- and this port deliberately gives projections no defining
#   clause, so that form never reduces.  Upstream builds a `Proj` *elimination*
#   and so must this.
# * `Param` is the parameterised record.  `Q.fst : {A : Set} -> Q A -> A` takes
#   its parameter before the record value, so the function-application spelling
#   is under-applied there even in a port that did give projections clauses.
# * `Nested` stacks two record splits, which is what pins the bottom-up order.
# * `NotFirstArg` / `NotFirstArgSecond` / `NotFirstArgWrong` put a data split in
#   front, so the eta branch is built at an inner `Case` and the reducer's
#   `splice` has to hit the right spine offset -- in *both* subtrees.
# * `Catchall` / `CatchallWrong` keep a catch-all beside the record split, which
#   is the branch `translateCompiledClauses` has to carry over when it empties
#   `conBranches`.
#
# # Verifying this suite is a must-fail
#
# Stub the guard out.  In `crates/agda-tc/src/compiled_clause.rs`,
# `eta_record_con_head` returns `None` unless the record's `eta_equality` is
# true; make it return the `ConHead` unconditionally and the `no` column of
# `Neutral`, `Param`, `Nested`, `NotFirstArg*`, `Catchall` and `NeutralT` flips
# to a WRONG-ACCEPT.  Make it return `None` always -- which is the state of the
# tree before this change -- and the `ok` column of the same rows reads
# OVER-REJECT.  Both were run.
#
# Every non-PASS verdict fails this suite, over-rejection included.  See the
# comment at the check itself for why this one differs from
# `ctor-disamb-oracle.sh` there.  AGDA-MISMATCH is still reported *ahead of*
# OVER-REJECT, because if real `agda` disagrees with `expect.tsv` the fixture is
# what is wrong.
#
# Measured with both stubs, 15 bodies x 2 variants = 30 rows:
#   feature on     30 PASS, exit 0
#   guard removed   8 WRONG-ACCEPT (the whole `no` column that can reach a case
#                   tree), exit 1
#   feature off     8 OVER-REJECT  (the whole `ok` column that needs eta),
#                   exit 1
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/eta-record-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  for v in Eta NoEta; do
    case "$v" in
      Eta)   recs="$src/records-eta.inc" ;;
      NoEta) recs="$src/records-noeta.inc" ;;
    esac
    { printf 'module %s%s where\n\n' "$stem" "$v"
      cat "$src/prelude.inc"; printf '\n'
      cat "$recs";            printf '\n'
      cat "$b"
    } > "$work/$stem$v.agda"
  done
done

fail=0
while read -r stem want_eta want_noeta; do
  [[ -z "${stem:-}" || "${stem:0:1}" == "#" ]] && continue
  for v in Eta NoEta; do
    case "$v" in
      Eta)   want="$want_eta"   ;;
      NoEta) want="$want_noeta" ;;
    esac
    f="$work/$stem$v.agda"
    if [[ ! -f "$f" ]]; then
      printf '%-26s MISSING BODY\n' "$stem$v"; fail=1; continue
    fi
    rm -rf "$work/_build"
    # No `-i $agdarepo/src/data/lib/prim` for `agda`: it collides with agda's
    # own bundled `prim` and every case dies on `AmbiguousTopLevelModuleName`,
    # which is a rejection for the wrong reason.  `ragda` does need it.
    agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
    rm -rf "$work/_build"
    "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
    ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
    ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
    verdict=PASS
    # AGDA-MISMATCH is reported ahead of OVER-REJECT on purpose: if real `agda`
    # disagrees with the expectation table then the fixture is wrong, and it
    # must be read as this suite's bug and not as the port being behind.
    [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
    if [[ "$ok_r" != "$want" && "$verdict" != "AGDA-MISMATCH" ]]; then
      if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
    fi
    # Unlike `ctor-disamb-oracle.sh`, an OVER-REJECT fails this suite too.  That
    # suite carries a known standing over-rejection and has to stay green around
    # it; this one has none, and if over-rejection were tolerated the whole
    # suite would pass with the feature deleted -- which is precisely what it
    # exists to detect.  A row that is genuinely expected to over-reject belongs
    # in a documented exception here, not in a silent pass.
    [[ "$verdict" != "PASS" ]] && fail=1
    printf '%-26s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
      "$stem$v" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
  done
done < "$src/expect.tsv"
exit $fail
