-- Agda.Builtin.FromNat itself (which carries a DISPLAY pragma): `3 : Nat`
-- is `fromNat 3 {{NumberNat}} {{top}}`, and this instance's fromNat is suc.
module AccLibraryFromNat where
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

thm : three ≡ suc (suc (suc (suc zero)))
thm = refl
