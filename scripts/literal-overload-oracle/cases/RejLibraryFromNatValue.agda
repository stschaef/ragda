-- As AccLibraryFromNat, but claims the raw value: `3` is 4 here.
module RejLibraryFromNatValue where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.FromNat

record ⊤ : Set where
  constructor tt

instance
  top : ⊤
  top = tt

  NumberNat : Number Nat
  NumberNat = record { Constraint = λ _ → ⊤ ; fromNat = λ n → suc n }

three : Nat
three = 3

thm : three ≡ suc (suc (suc zero))
thm = refl
