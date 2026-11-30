-- Twin of AccCopyRecInParam: the copied field has type `T (not b)`, not
-- `T b`.
module RejCopyRecInParamWrongPar where
open import Prelude0

module M (b : Bool) where
  record W : Set where
    constructor mk
    field v : T b

module P (b : Bool) where
  open M (not b)
  get : W → T b
  get x = W.v x
