module RejBlockedPatternWrongValue where

-- The postponed lambda, once checked, computes `false` on `true`.

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

app : {A B : Set} → (A → B) → A → B
app f x = f x

t : app (λ { true → false ; false → true }) true ≡ true
t = refl
