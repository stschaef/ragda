-- Twin of AccCopyDataInParam: matching on the copied constructor at the
-- wrong index (`cons` cannot have index `zero`).
module RejCopyDataInParamIndex where
open import Prelude0

module M (A : Set) where
  data Vec : Nat → Set where
    nil  : Vec zero
    cons : {n : Nat} → A → Vec n → Vec (suc n)

module P (B : Set) (b : B) where
  open M B
  hd : Vec zero → B
  hd (cons x xs) = x
