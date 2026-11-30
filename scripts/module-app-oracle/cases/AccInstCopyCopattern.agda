-- issue #1413: `open R {{...}}` copies stay projections, so a copattern
-- written with the copy's name defines the field and the definition computes.
module AccInstCopyCopattern where
open import Prelude0

record Eq (A : Set) : Set where
  field
    _==_ : A → A → Bool

open Eq {{...}}

instance
  EqNat : Eq Nat
  _==_ {{EqNat}} zero    zero    = true
  _==_ {{EqNat}} zero    (suc y) = false
  _==_ {{EqNat}} (suc x) zero    = false
  _==_ {{EqNat}} (suc x) (suc y) = x == y

w : T (suc zero == suc zero)
w = unit
