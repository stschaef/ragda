module AccSplitTreeOrder where

-- The same function: the equations that do hold by the split tree's order.

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : (A : Set) → A → Bool → A ≡ Bool → Bool
f .Bool true true refl = true
f _     _    _    _    = false

r1 : ∀ a → f Bool a false refl ≡ false
r1 a = refl

r2 : f Bool true true refl ≡ true
r2 = refl

r3 : f Bool false true refl ≡ false
r3 = refl
