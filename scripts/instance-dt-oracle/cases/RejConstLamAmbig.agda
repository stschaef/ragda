module RejConstLamAmbig where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
record C (F : Nat → Set) : Set where
  field val : Nat
open C {{...}}
instance
  c1 : C (λ _ → Nat)
  c1 = record { val = 1 }
  cg : {F : Nat → Set} → C F
  cg = record { val = 2 }
x : Nat
x = val {λ _ → Nat}
