-- `open R C` with `C` the last module parameter copies each projection as a
-- projection (`copy_def_`'s `isVar0` disjunct, issue #1413), so after
-- `open R` a projection pattern `.ob` has two candidates that both survive
-- `tryDisambiguate False` (`Rules/LHS.hs:1785`): `R.ob` and the copy.  They
-- differ only in the principal argument's `Origin`; upstream takes the head.
-- This is `Cubical.Categories.Instances.Quotient`'s `QuotientCategory .ob`.
-- The `refl` rows pin which field each clause defined.
module AccProjPatOpenSelfCopy where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set₁ where
  field
    ob : Set
    el : ob
    nx : Nat

module _ (C : R) where
  open R C

  open R
  D : R
  D .ob = Bool
  D .el = true
  D .nx = suc (nx C)

  -- Prefix projection patterns, too.
  E : R
  ob E = Nat
  el E = nx C
  nx E = 7

  t1 : R.el D ≡ true
  t1 = refl

  t2 : R.nx D ≡ suc (R.nx C)
  t2 = refl

  t3 : R.el E ≡ R.nx C
  t3 = refl
