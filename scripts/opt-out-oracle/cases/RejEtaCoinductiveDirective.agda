module RejEtaCoinductiveDirective where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record S : Set where
  coinductive
  eta-equality
  field
    hd : Nat
    tl : S
open S
_ : (s : S) → s ≡ record { hd = hd s ; tl = tl s }
_ = λ s → refl
