module RejInstanceConParamsWrongType where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

record P (A : Set) : Set where
  instance constructor p

it : {A : Set} {{x : A}} → A
it {{x}} = x

t : it {P Nat} ≡ p {Bool}
t = refl
