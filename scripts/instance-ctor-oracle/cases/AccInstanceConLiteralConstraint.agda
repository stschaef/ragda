module AccInstanceConLiteralConstraint where
open import Agda.Primitive
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.FromNat
open import Agda.Builtin.Unit

instance
  fromNatℕ : Number ℕ
  fromNatℕ = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }

f : (A : ℕ → Set) → A 0 → A 0
f A x = x
