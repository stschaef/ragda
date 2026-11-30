{-# OPTIONS --experimental-lazy-instances #-}
-- Two candidates, goal blocked on a meta that a later argument solves:
-- upstream postpones (shouldBlockOverlap), this port tries both and keeps
-- the unique survivor once the meta is known.
module AccLazyInstBlocked where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record Default (A : Set) : Set where
  field def : A
open Default ⦃ ... ⦄

instance
  dNat : Default Nat
  dNat = record { def = 3 }
  dBool : Default Bool
  dBool = record { def = true }

pick : {A : Set} → ⦃ Default A ⦄ → A → A
pick ⦃ d ⦄ _ = Default.def d

t1 : pick 0 ≡ 3
t1 = refl

t2 : pick false ≡ true
t2 = refl

t3 : def ≡ 3
t3 = refl
