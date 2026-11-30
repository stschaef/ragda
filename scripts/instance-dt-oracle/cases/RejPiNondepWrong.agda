module RejPiNondepWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record C (A : Set) : Set where
  field val : Nat
open C {{...}}
instance
  c1 : C (Nat → Bool)
  c1 = record { val = 1 }
  c2 : C (Bool → Bool)
  c2 = record { val = 2 }
bad : val {Bool → Bool} ≡ 1
bad = refl
