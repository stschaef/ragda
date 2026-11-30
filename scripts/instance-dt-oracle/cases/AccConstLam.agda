module AccConstLam where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record C (F : Nat → Set) : Set where
  field val : Nat
open C {{...}}
instance
  c1 : C (λ _ → Nat)
  c1 = record { val = 1 }
  c2 : C (λ _ → Bool)
  c2 = record { val = 2 }
ok : val {λ _ → Bool} ≡ 2
ok = refl
