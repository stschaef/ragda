-- Twin of AccCopyDataInParam: `Q.hd Q.one` is `false`, the argument `P` was
-- applied to, so `T` of it is empty.
module RejCopyDataInParamValue where
open import Prelude0

module M (A : Set) where
  data Vec : Nat → Set where
    nil  : Vec zero
    cons : {n : Nat} → A → Vec n → Vec (suc n)

module P (B : Set) (b : B) where
  open M B
  one : Vec (suc zero)
  one = cons b nil
  hd : Vec (suc zero) → B
  hd (cons x xs) = x

module Q = P Bool false

w : T (Q.hd Q.one)
w = unit
