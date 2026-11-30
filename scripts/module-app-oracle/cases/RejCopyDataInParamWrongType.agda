-- Twin of AccCopyDataInParam: the copy is `M B`'s, so its constructor takes
-- a `B`, not a `Bool`.
module RejCopyDataInParamWrongType where
open import Prelude0

module M (A : Set) where
  data Vec : Nat → Set where
    nil  : Vec zero
    cons : {n : Nat} → A → Vec n → Vec (suc n)

module P (B : Set) (b : B) where
  open M B
  one : Vec (suc zero)
  one = cons true nil
