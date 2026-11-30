-- Two records have exactly the field `a`, so guessRecordType postpones;
-- the second argument then solves A := R₂ and the postponed record
-- expression is checked at R₂.  Committing to the first candidate instead
-- would make A := R₁ and reject.
module AccGuessAmbiguousResolved where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R₁ : Set where
  field a : Nat

record R₂ : Set where
  field a : Nat

g : {A : Set} → A → A → A
g x _ = x

r₂ : R₂
r₂ = record { a = 0 }

z = g (record { a = 1 }) r₂

chk : R₂.a z ≡ 1
chk = refl
