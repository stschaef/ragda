{-# OPTIONS --cubical #-}
module CubicalPath where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

refl' : {A : Set} {x : A} → x ≡ x
refl' {x = x} = λ i → x

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym p i = p (primINeg i)

tr : {A B : Set} → A ≡ B → A → B
tr p a = primTransp (λ i → p i) i0 a
