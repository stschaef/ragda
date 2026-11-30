-- A record copied by `open M (not b)` inside a parameterised module and used
-- there: the copy's `recClause` and `recTel` are applied to the enclosing
-- parameter, and its field has type `T (not b)`.  η holds for the copy.
module AccCopyRecInParam where
open import Prelude0

module M (b : Bool) where
  record W : Set where
    constructor mk
    field v : T b

module P (b : Bool) where
  open M (not b) public
  get : W → T (not b)
  get x = W.v x
  η : (x : W) → x ≡ mk (W.v x)
  η x = refl

open P false

w : T true
w = get (mk unit)
