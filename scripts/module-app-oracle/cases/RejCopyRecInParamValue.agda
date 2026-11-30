-- Twin of AccCopyRecInParam: `open P true` makes the copied field's type
-- `T (not true) = Empty`.
module RejCopyRecInParamValue where
open import Prelude0

module M (b : Bool) where
  record W : Set where
    constructor mk
    field v : T b

module P (b : Bool) where
  open M (not b) public
  get : W → T (not b)
  get x = W.v x

open P true

w : T false
w = get (mk unit)
