#!/usr/bin/env bash
# pickName (TypeChecking/Unquote.hs:201-216): the binder name a reflected `pi`
# with a "_" binder gets from the head of its domain.  Every row compares that
# name, a String, against a literal by refl, so a wrong name is a wrong ACCEPT.
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.
#
# upstream reads `nameConcrete` of the OCCURRENCE of the domain's name, which an
# import's `renaming` changes (Scope/Monad.hs:397-399, :958): `Nat to Hombre`
# gives "h", not "n" (Succeed/Issue5048).  ragda's name handle carries the
# occurrence's spelling as upstream's QName does (syntax_internal::QNameId),
# through Def, Proj and LitQName.  RejRenamed was a wrong accept at 091b12ae:
# ragda answered "n" from the canonical spelling.
# AccRenamedUnused: the renamed spelling exists but no occurrence uses it;
# agda says "n" and so does ragda.
# *QuoteRenamed: the head is `quote N₁.Hombre`, read back through checkType.
# *RenamedProj: a renamed projection; agda says "c" (Car), not "e" (Elem).
# RejRenamedImported / AccRenamedImported: the respelled occurrence is in an
# imported module (HelperRenamed, a helper and not a row); agda says "n" there,
# cold or from the interface (its serialiser keeps one spelling per NameId, the
# first it meets), and ragda refuses (QNames::occurrence_spelling): the "n"
# twin is the one documented over-reject.
# *RenamedBoth: this module and the import both respell Nat; the occurrence is
# this module's own, agda says "h" and so does ragda.
#
# Where ragda cannot know the spelling the binder gets a reserved name
# (reflection::unquote::PICKED_NAME_UNKNOWN), which must never be what a named
# argument is matched against (insertImplicit', Implicit.hs:229): agda has "h"
# there, so `g {h = 1}` binds that argument in agda and a later `{h : Nat}` in
# ragda.  *NamedPicked / *NamedLater: a HIDDEN reflected pi whose binder
# pickName names from a respelled head.  RejNamedPicked was a wrong accept at
# bf323491.  *WildParam: a VISIBLE such binder; a clause's wildcard takes its
# name (useNamesFromPattern, ProblemRest.hs:37-55) and a where block's record
# takes the clause context as hidden parameters of its projections.
# RejWildParam was a wrong accept at bf323491.
# *NamedUnused: the renamed spelling exists, the quoted occurrence is `Nat`;
# agda names the binder "n" and so does ragda.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/pickname-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" AccRenamedImported "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Helper*) continue ;; esac
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  # A known row must be REFUSED (86).  42 would be ragda answering with the
  # wrong binder name, which is the guess this oracle exists to rule out.
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad
