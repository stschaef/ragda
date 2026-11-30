-- Twin of AccCopyDataNested: `Q.here` inhabits `Q.D b b` only, so the copy
-- must keep its index tied to the second module parameter.
module RejCopyDataNested where
open import Prelude0

module M (A : Set) (a : A) where
  data D : A → Set where
    here : D a

module P (B : Set) where
  module Q (b : B) where
    open M B b public
  get : (b c : B) → Q.D b c
  get b c = Q.here
