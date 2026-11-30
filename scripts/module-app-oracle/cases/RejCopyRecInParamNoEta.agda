-- Twin of AccCopyRecInParam: the original has no η, so the copy used inside
-- a parameterised module must not have it either.
module RejCopyRecInParamNoEta where
open import Prelude0

module M (b : Bool) where
  record W : Set where
    no-eta-equality
    constructor mk
    field v : T b

module P (b : Bool) where
  open M (not b)
  η : (x : W) → x ≡ mk (W.v x)
  η x = refl
