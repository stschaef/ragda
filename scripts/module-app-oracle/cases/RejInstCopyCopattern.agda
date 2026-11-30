-- Twin of AccInstCopyCopattern: the instance copy's clauses must compute
-- to `false` here.
module RejInstCopyCopattern where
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

w : T (suc zero == zero)
w = unit
