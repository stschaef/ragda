{-# OPTIONS --type-in-type #-}
module RejPosIx2 where

data ⊥ : Set where

-- As P695, but the offending parameter is the *second* one, and the first is
-- implicit -- which is the shape `_≡_ {A} (x : A)` has in test/Fail/Issue690.
data Eq2 {B : Set} (A : Set) : Set → Set where
  rfl2 : Eq2 {B} A A

data D2 : Set where
  abs2 : Eq2 {⊥} D2 ⊥ → D2
