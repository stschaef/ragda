{-# OPTIONS --no-infer-absurd-clauses #-}
module RejNoInferAbsurd where

data ⊥ : Set where
record ⊤ : Set where
data Bool : Set where
  false true : Bool

T : Bool → Set
T false = ⊥
T true  = ⊤

f : (b : Bool) → T b → Bool
f true _ = true
