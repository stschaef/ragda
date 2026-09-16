#!/usr/bin/env bash
# What `import M as N` puts in scope, checked against real `agda` 2.9.0.
#
#   scripts/import-as-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* are allowed to differ --
# this port rejects a great deal at 86 (`unimplemented`) where `agda` gives 42
# -- because the question is what is *accepted*, not how it is worded.
#
# # Why an oracle and not `cargo test`
#
# An alias is a *scope* fact, and the failure mode of a scope fact is that a
# module sees a name it should not.  That is a wrong accept, and nothing in the
# unit tests can see it: the resulting program is well-typed, well-scoped by
# this build's own lights, and produces no diagnostic at all.  The only
# instrument that sees it is a file whose acceptance *depends* on a name being
# absent, run against a binary that gets the answer right.
#
# So every `Rej*` here is a name that must NOT resolve, and every one is
# paired with an `Acc*` that differs by one token.  Read the two together: a
# build that refused every `as` clause outright -- sound, and useless -- passes
# all thirteen `Rej*` rows and fails every `Acc*` one.
#
# # What `scopeCheckImport` actually binds (`ConcreteToAbstract.hs:2625-2635`)
#
# Three branches, and the middle one is the whole reason this suite exists:
#
# | form | binds | the row |
# |---|---|---|
# | `import M as N` | `N`, by `bindModule privateAccessInserted`.  **Not** `M`. | `AccAliasQualified` / `RejOriginalAfterAlias` |
# | `import M as _` | *nothing*.  `whenNothing as` guards the `bindQModule`, and `as` is `Just` here. | `RejAsUnderscoreQualified` |
# | `import M`      | `M`, by `bindQModule`, into `scopeImports`. | `AccPlainImportQualified` |
#
# `RejOriginalAfterAlias` is the sharp one.  A port that reached for
# `bindQModule` alongside `bindModule` -- the obvious "bind both spellings"
# reading -- accepts it, and nothing else in the tree would notice.
#
# `privateAccessInserted` is not decoration either: `RejAliasNotReexported`
# puts the import inside a nested module and opens that module from outside.
# With `PublicAccess` the alias is re-exported and the file is accepted.  Its
# control is `AccAliasInsideModule`, which is the same nesting with the use
# *inside*; without that row, `RejAliasNotReexported` would pass for a build
# that simply could not put an import inside a module at all.
#
# # `open import M as N`, and what the directive filters
#
# With `open`, upstream applies the import directive to the **opening**
# (`checkOpen kwr (Just m) name dir`) and binds the alias to the *whole*
# module.  So `hiding`/`using` restrict the unqualified names and leave the
# alias alone:
#
#   * `RejOpenImportAsHidden` -- `hiding (foo)` then bare `foo`: gone.
#   * `AccOpenImportAsHiddenQualified` -- the same file, `L.foo`: still there.
#   * `RejOpenImportAsUsing` / `AccOpenImportAsUsingQualified` -- the same pair
#     for `using`.
#   * `RejOpenImportAsRenamingOld` / `AccOpenImportAsRenaming` -- a renamed
#     name is gone under its old spelling and present under its new one.
#
# A build that applied the directive to the alias's scope instead of to the
# opening fails the three `Acc*` rows; one that applied it to neither fails the
# three `Rej*` rows.
#
# # `import M using (...)` with no `open`, which was a wrong accept
#
# The other branch of `scopeCheckImport` applies the directive to the imported
# module's **own scope** rather than to an opening
# (`ConcreteToAbstract.hs:2676-2683`).  A non-opening import has only the
# qualified spelling, so that is what the directive filters.  Measured at the
# tip before that branch did anything with `dir` at all -- it returned it
# untouched -- `import AsLib using (A; foo)` followed by `AsLib.bar` was
# **exit 0 here and exit 42 under `agda`**, in all three of `using`,
# `hiding` and `renaming`, with and without an `as` clause.  That is a name
# in scope that should not be, i.e. the failure mode this whole suite is for,
# and it was found by writing the `as` half of the pair and then asking what
# the half without `as` did.
#
# `RejImportUsingNoOpen` / `AccImportUsingNoOpen`,
# `RejImportAsUsingNoOpen` / `AccImportAsUsingNoOpen`,
# `RejImportHidingNoOpen` / `AccImportHidingNoOpen` and
# `RejImportRenamingNoOpenOld` / `AccImportRenamingNoOpen` are the four pairs.
#
# # The collision rows, which are named the way `agda` named them
#
# `bindModule` is `addModuleToScope`, which is
# `Map.insertWith (flip List1.union)`: it **appends**, it does not replace and
# it does not error.  So an alias colliding with a module already in scope is
# not by itself a clash -- `agda` 2.9.0 accepts all three of
# `AccAliasCollidesWithLocalModule`, `AccAliasCollidesWithLocalModuleOther` and
# `AccAliasDuplicate`, and the suite is named from that measurement rather than
# from an expectation.  `~/agda/test/Fail/Issue481` *is* `[ShadowedModule]`,
# but only because it also carries a module argument, which routes it through
# `checkModuleMacro` -> `newModuleName` -> `checkForModuleClash`.  That form is
# refused by this build (`pipeline.rs`, `D::Import`), so it has no row here.
#
# # The instance hole, and the four rows that are refused because of it
#
# `InstanceArguments.hs`'s `candidate` opens with
# `ifNotM (isNameInScope q <$> getScope) (return Nothing)`: an instance the
# current scope cannot name is not a candidate.  This port has no scope in the
# type-checking environment and so cannot run that filter --
# `instance_arguments::add_typed_instance` says so, and already refused a
# `private instance` for it.  Making `as` clauses bind their alias turned that
# latent hole into two live wrong accepts, both in `~/agda/test/Fail` and both
# measured at exit 0 before the refusals below existed:
#
#   * `Issue4373` -- `import Issue4373.A as A hiding (t)`, `t` the only
#     instance of `A.T`.
#   * `Issue1913b` -- `import ... as I` inside a nested `module _ where`, the
#     instance used after that module closes.
#
# `pipeline.rs`'s `D::Import` arm now refuses the three shapes that can leave a
# definition in the signature with **no concrete spelling at all**: an import
# inside a nested module, `as _` where nothing else binds the module, and a
# `using`/`hiding` clause on an import that does not `open`.  So
# `AccAliasInsideModule`, `AccImportUsingNoOpen`, `AccImportAsUsingNoOpen` and
# `AccImportHidingNoOpen` read OVER-REJECT.  Their `Rej*` twins still pass, and
# read them together: the `Rej` rows are refusals now, not decisions.
#
# Two rows show the refusals are not blunter than the reasoning:
# `AccImportRenamingNoOpen` passes at exit 0, because `renaming` leaves every
# name a spelling (the new one) and so cannot open the hole;
# `AccOpenImportAsHiddenQualified` and `AccOpenImportAsUsingQualified` pass
# because with `open` the directive applies to the *opening* and `M.x` still
# resolves, which is exactly why `agda` accepts them too.
#
# # The two `IllformedAsClause` rows, which are over-rejections on purpose
#
# `AccAliasQualifiedName` (`as Foo.Bar`) and `AccAliasNotAName` (`as (Set)`)
# both exit **0** under `agda`: it warns `[IllformedAsClause]`, discards the
# clause, and checks the file as if no `as` had been written.  This port has
# no such warning, so it refuses the form -- accepting the file with no record
# of the warning is the thing it must not do.  Both rows read OVER-REJECT, and
# that is the intended state; they exist so the refusal is measured rather than
# assumed, and so that porting the warning has a row to turn green.
#
# # What this suite deliberately cannot tell apart
#
# A case this port refuses at 86 and one it checks and rejects correctly both
# read `no`.  That is why the `Acc*` half of each pair is here.  Read the exit
# codes in the output, not only the verdicts: a `Rej*` at 42 means the scope
# checker got far enough to make the decision, a `Rej*` at 86 means a gate
# upstream of it was shut and the row is evidence only as far as its twin is.
#
# # The layout
#
# `lib/*.agda` are the modules the cases import -- nothing but postulates and
# one submodule, so that no case can be rejected for a reason that is not about
# scope.  `cases/*.agda` are complete modules, copied in as they stand: the
# import line is the variable under test, so it cannot come from the runner.
# `agda` runs with `--no-libraries` and its own bundled prim library; `ragda`
# gets `-i $AGDA/src/data/lib/prim`, which is how `scripts/score.sh` runs it.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/import-as-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

cp "$src"/lib/*.agda "$work/"
cp "$src"/cases/*.agda "$work/"

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  case "$stem" in Acc*|Rej*) ;; *) continue ;; esac
  rm -rf "$work/_build"
  agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  rm -rf "$work/_build"
  "$ragda" --ignore-interfaces --no-write-interfaces \
    -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  # A `Rej*` this port refuses at 86 is still a rejection, and sound.  An
  # `Acc*` it refuses is an over-rejection, reported as OVER-REJECT so it is
  # never confused with the wrong-accept column, which is the fatal one.
  if [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  # **AGDA-MISMATCH wins**, and is written after the two above for that reason
  # -- `scripts/cubical-oracle.sh` records what happened when it was written
  # first and silently overwritten: a case whose *name* was wrong was reported
  # as this port being behind, and the suite stayed green.  A suite that cannot
  # tell "this port is behind" from "I wrote the case wrong" is not an oracle.
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-38s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail
