module AccInstanceConParamsDropped where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

record P (A : Set) : Set where
  instance constructor p

it : {A : Set} {{x : A}} → A
it {{x}} = x

t : it {P Nat} ≡ p
t = refl
