{-# OPTIONS --guardedness #-}
module RejCycleCoinductive where

open import Agda.Builtin.Equality

data ⊥ : Set where

record S : Set where
  coinductive
  constructor In
  field out : S
open S

-- A coinductive constructor is weakly rigid (Free/Base.hs:243): x ≡ In x
-- is not absurd.
f : {x : S} → x ≡ In x → ⊥
f ()
