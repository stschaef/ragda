-- Coverage.hs:171: with the flag off the absurd case stays missing.
{-# OPTIONS --no-infer-absurd-clauses #-}
module RejNoInferAbsurd where
data Bool : Set where
  true false : Bool
data D : Bool → Set where
  c : D true
data Nat : Set where
  zero : Nat
f : (b : Bool) → D b → Nat
f true c = zero
