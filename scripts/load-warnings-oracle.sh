#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# What a `Cmd_load` says about warnings and error warnings, checked against
# real `agda` 2.9.0, buffer by buffer.
#
#   scripts/load-warnings-oracle.sh [path-to-ragda]
#
# Each case is a small project written into a scratch directory and one
# `Cmd_load` of the file named in the case, run under `--interaction` from
# that directory by both binaries.  Every status line and every `*All …*` /
# `*Error*` info buffer is extracted in order (absolute paths cut to the file
# name) and compared:
#
#   PASS        ragda prints exactly what agda prints;
#   REFUSED     ragda says "not implemented" (allowed: cannot say is never a
#               wrong answer);
#   MISMATCH    ragda prints something else.  This fails the suite.
#
# A case whose name starts `Pass` must PASS (the reach half): a build that
# simply refused everything would otherwise pass the suite.  `Ref` cases are
# documented gaps; they must not MISMATCH.
#
# What the cases pin:
#
# * PassSafePostulate / PassSafePostulateGoal: `SafeFlagPostulate` is an
#   error *warning*; an interaction load does not stop at it.  `cmd_load'`
#   checks the module to the end and `Cmd_metas` lists it under
#   `*All Errors*` / `*All Goals, Errors*` with status "" (`test/interaction/
#   Issue639`).  A batch run still exits 42 on it.
# * PassSafePostulateWarn: the same with a benign warning beside it
#   (`*All Errors, Warnings*`): errors first, then `———— Warnings ———`.
# * PassMissingDefinition: the other scope-level error warning an
#   interaction load continues past (`turnLoneSignaturesIntoAxioms`).
# * PassSafeNonTerminating / PassSafeTerminating: the nicifier's
#   `unsafeDeclarationWarning`s are NOT continued past under --safe:
#   `niceDecls` raises them on the spot, so agda answers `*Error*`.  (Found
#   by this suite: continuing past them printed `*All Errors*`.)
# * RefSafeTwoPragmas: two of them in different `niceDecls` calls; upstream
#   raises the first call's only, this port reports both: refused.
# * PassGoalWarn: a load with goals and a benign warning, `*All Goals,
#   Warnings*` (`test/interaction/Issue3829`).
# * PassShadowedModule / PassShadowedDataModule: `[ShadowedModule]` with
#   `prettyShadowedModule`'s "Previous definition of (datatype) module D at
#   …" (`test/interaction/Issue8105ShadowedModule`).
# * RefSafePostulateTypeError: the error warning and then a type error: the
#   `*Error*` buffer lists the warnings too (`getAllWarningsOfTCErr`).
# * PassSubdirImport: `cmd_load'`'s `setCommandLineOptions' (projectRoot fp
#   m)` -- relative include directories are relative to the loaded file's
#   project root, so `Sub/B.agda` (inferred name `B`) finds `Sub/A.agda`
#   under `-i .` (`test/interaction/Issue2592`).
# * RefSubdirImportWarn: the same, with a warning in the import, which
#   `getAllWarnings` lists and this port does not carry across the import.
#
# Must-fail (run when this was written): listing the error warning under
# warnings instead of errors turns PassSafePostulate into MISMATCH
# (`*All Warnings*`); dropping the warnings of a load with goals turns
# PassGoalWarn into MISMATCH (`*All Goals*`); resolving the include directories against the working
# directory turns PassSubdirImport into MISMATCH (`[ModuleNameUnexpected]`).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
case "$ragda" in /*) ;; *) ragda="$root/$ragda" ;; esac
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
bad=0

# The buffers, one per line, paths cut to the file name.
buffers() {
  grep -oE '\(agda2-status-action "[^"]*"\)|"\*(All[^"]*|Error)\*" "([^"\\]|\\.)*"' "$1" \
    | sed -E 's|/[^ "]*/([^/ "]+\.agda)|\1|g'
}

# $1 = case name, $2 = file to load (relative), $3 = flags; the case's files
# are already in $tmp/$1.
run_case() {
  local n=$1 file=$2 flags=$3 d="$tmp/$1"
  local cmd="IOTCM \"$file\" None Indirect (Cmd_load \"$file\" [])"
  # shellcheck disable=SC2086
  (cd "$d" && printf '%s\n' "$cmd" | systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G \
    agda --interaction -i . --ignore-interfaces --no-default-libraries $flags > "$tmp/$n.agda.out" 2>&1)
  # shellcheck disable=SC2086
  (cd "$d" && printf '%s\n' "$cmd" | systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G \
    "$ragda" --interaction -i . -i "$prim" --ignore-interfaces --no-write-interfaces --no-default-libraries $flags \
    > "$tmp/$n.ragda.out" 2>&1)
  buffers "$tmp/$n.agda.out" > "$tmp/$n.a"
  buffers "$tmp/$n.ragda.out" > "$tmp/$n.r"
  local v
  if cmp -s "$tmp/$n.a" "$tmp/$n.r"; then v=PASS
  elif grep -q "not implemented in this port" "$tmp/$n.r"; then v=REFUSED
  else v=MISMATCH
  fi
  if [ "$v" = REFUSED ] && [ "${n#Pass}" != "$n" ]; then v="MISMATCH (a Pass case refused)"; fi
  # Ref* rows are documented refusals: the gate's row diff exempts only the
  # word KNOWN-OVER-REJECT for a new oracle's rows.
  if [ "$v" = REFUSED ] && [ "${n#Ref}" != "$n" ]; then v=KNOWN-OVER-REJECT; fi
  printf "%-28s %s\n" "$n" "$v"
  case $v in
    MISMATCH*)
      bad=1
      diff "$tmp/$n.a" "$tmp/$n.r" | sed 's/^/    /' | cut -c1-300
      ;;
  esac
}

mk() { mkdir -p "$(dirname "$tmp/$1")"; cat > "$tmp/$1"; }

mk PassSafePostulate/M.agda <<'EOF'
module M where

postulate A : Set
EOF
run_case PassSafePostulate M.agda --safe

mk PassSafePostulateGoal/M.agda <<'EOF'
module M where

postulate A : Set

id : A → A
id = λ a → ?
EOF
run_case PassSafePostulateGoal M.agda --safe

mk PassSafePostulateWarn/M.agda <<'EOF'
module M where

postulate A : Set

f : A → A
f a = a
f a = a
EOF
run_case PassSafePostulateWarn M.agda --safe

mk PassGoalWarn/M.agda <<'EOF'
module M where

data T : Set where
  a b : T

f : T → T
f t = ?
f a = a
EOF
run_case PassGoalWarn M.agda ""

mk PassMissingDefinition/M.agda <<'EOF'
module M where

A : Set

B : Set
B = ?
EOF
run_case PassMissingDefinition M.agda ""

mk PassSafeNonTerminating/M.agda <<'EOF'
module M where

data D : Set where
  d : D

{-# NON_TERMINATING #-}
f : D → D
f x = f x
EOF
run_case PassSafeNonTerminating M.agda --safe

mk PassSafeTerminating/M.agda <<'EOF'
module M where

data D : Set where
  d : D

{-# TERMINATING #-}
f : D → D
f x = f x

g : D → D
g x = ?
EOF
run_case PassSafeTerminating M.agda --safe

mk RefSafeTwoPragmas/M.agda <<'EOF'
module M where

data D : Set where
  d : D

{-# TERMINATING #-}
f : D → D
f x = f x

module N where
  {-# NON_TERMINATING #-}
  g : D → D
  g x = g x
EOF
run_case RefSafeTwoPragmas M.agda --safe

mk PassShadowedModule/M.agda <<'EOF'
module M where

module N where

module N where
EOF
run_case PassShadowedModule M.agda ""

mk PassShadowedDataModule/M.agda <<'EOF'
module M where

data D : Set where

module D where
EOF
run_case PassShadowedDataModule M.agda ""

mk RefSafePostulateTypeError/M.agda <<'EOF'
module M where

postulate A B : Set

f : A → B
f a = a
EOF
run_case RefSafePostulateTypeError M.agda --safe

mk PassSubdirImport/Sub/A.agda <<'EOF'
postulate T : Set
EOF
mk PassSubdirImport/Sub/B.agda <<'EOF'
import A
EOF
run_case PassSubdirImport Sub/B.agda ""

mk RefSubdirImportWarn/Sub/A.agda <<'EOF'
{-# REWRITE #-}
EOF
mk RefSubdirImportWarn/Sub/B.agda <<'EOF'
import A
EOF
run_case RefSubdirImportWarn Sub/B.agda ""

exit $bad
