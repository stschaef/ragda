-- `7 : Small` is `mk 7`, not `mk 8`.
module RejConstraintValue where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import LitOv.Number

thm : (Small → Nat) → Set
thm f = f 7 ≡ f (mk 8)

prf : thm Small.val
prf = refl
