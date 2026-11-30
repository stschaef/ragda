{-# OPTIONS --no-projection-like #-}
module AccPLNoProjectionLike where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record P (A : Set) (n : Nat) : Set where
  constructor mk
  field the : A
open P

get : (A : Set) (n : Nat) → P A n → A
get A n p = the p

t1 : get Bool 3 (mk true) ≡ true
t1 = refl

t2 : (p : P Bool 2) → get Bool 2 p ≡ the p
t2 p = refl
