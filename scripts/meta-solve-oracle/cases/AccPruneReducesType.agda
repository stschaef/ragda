-- Succeed/Issue3177.  Pruning `x` from `Y : (x y : A) → Phantom x` is
-- possible only after reducing `Phantom x` to `A`: reallyNotFreeIn's
-- forceNotFree arm (MetaVars/Occurs.hs:1083, Free/Reduce.hs:72).  Then
-- `Z y z == rigid (Y x y)` prunes `Y`, and everything is solved.
module AccPruneReducesType where

open import Agda.Builtin.Equality

postulate
   A : Set

Phantom : A → Set
Phantom _ = A

postulate
  rigid : A → A

mutual
  X : A → A → A → A
  X = _

  Y : (x y : A) → Phantom x
  Y = _

  c₁ : (x y : A) → X x y y ≡ rigid y
  c₁ x y = refl

  c₂ : (x y z : A) → X x y z ≡ rigid (Y x y)
  c₂ x y z =  refl
