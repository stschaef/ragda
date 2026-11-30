-- Twin of RejCopyRecInParamNoEta: without η the same equation holds by
-- matching on the copied constructor (a `pattern` record).
module AccCopyRecInParamNoEtaMatch where
open import Prelude0

module M (b : Bool) where
  record W : Set where
    no-eta-equality
    pattern
    constructor mk
    field v : T b

module P (b : Bool) where
  open M (not b)
  η : (x : W) → x ≡ mk (W.v x)
  η (mk v) = refl
