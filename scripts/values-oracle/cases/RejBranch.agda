module RejBranch where
open import Common
f : Bool → Nat
f true = 1
f false = 0
not : Bool → Bool
not true = false
not false = true
_ : f (not true) ≡ 1
_ = refl
