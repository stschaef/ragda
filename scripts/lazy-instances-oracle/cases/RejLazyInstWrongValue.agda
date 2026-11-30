{-# OPTIONS --experimental-lazy-instances #-}
-- The twin of AccLazyInstBlocked with the wrong expected value.
module RejLazyInstWrongValue where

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

t1 : pick 0 ≡ 4
t1 = refl
