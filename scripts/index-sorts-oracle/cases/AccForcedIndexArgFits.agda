{-# OPTIONS --cubical-compatible #-}
-- The same meta-sort solution, where the argument does fit.
module AccForcedIndexArgFits where

data Singleton {a} {A : Set a} : A → Set a where
  [_] : ∀ x → Singleton x

data Bool : Set where
  true false : Bool

data ⊤ : Set where
  tt : ⊤

data ⊥ : Set where

T : Bool → Set
T true  = ⊤
T false = ⊥

s : Singleton true
s = [ true ]

ok : T true
ok = tt
