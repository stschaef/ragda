-- A data type copied by `open M B` *inside* a parameterised module and used
-- there: `instantiateDef` applies the copy's `dataClause` to the enclosing
-- module's parameters (Substitute.hs `Apply Defn`'s Datatype arm).
module AccCopyDataInParam where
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
  w : hd one ≡ b
  w = refl

module Q = P Bool true

w : T (Q.hd Q.one)
w = unit
