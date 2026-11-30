-- FROMNAT is bound (transitively, through LitOv.Reexport), but fromNat is
-- not in scope here, so `3 : Nat` stays a raw literal (#4925).  Number Nat
-- exists, so the overloaded reading would also be 3; the refl below is
-- what pins the value.
module AccTransitiveNotInScope where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import LitOv.Reexport

n : Nat
n = 3

thm : n ≡ suc (suc (suc zero))
thm = refl
