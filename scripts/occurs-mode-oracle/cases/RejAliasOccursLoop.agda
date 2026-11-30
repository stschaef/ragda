{-# OPTIONS --cubical #-}
module RejAliasOccursLoop where

-- A postponed RHS (an extended lambda against the meta type of `w`, which
-- under --cubical postpones) leaves the DontRunMetaOccursCheck alias in
-- w's clause body.  When `f = w` solves the type, the alias is assigned
-- with no look into the mutual block (initOccursCheck's Set.empty), so its
-- own occurrence in w's body does not block it.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

f : Nat → Nat
f = w
  where
  w : _
  w = λ { zero → zero ; (suc n) → w (suc n) }

t : f 3 ≡ 0
t = refl
