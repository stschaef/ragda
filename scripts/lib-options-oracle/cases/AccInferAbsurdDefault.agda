-- The missing case `f false x` has an empty telescope (D false has no
-- constructor), so the default --infer-absurd-clauses fills it in.
module AccInferAbsurdDefault where
data Bool : Set where
  true false : Bool
data D : Bool → Set where
  c : D true
data Nat : Set where
  zero : Nat
f : (b : Bool) → D b → Nat
f true c = zero
