-- The same with the flag off and the absurd clause written out.
{-# OPTIONS --no-infer-absurd-clauses #-}
module AccNoInferAbsurdExplicit where
data Bool : Set where
  true false : Bool
data D : Bool → Set where
  c : D true
data Nat : Set where
  zero : Nat
f : (b : Bool) → D b → Nat
f true c = zero
f false ()
