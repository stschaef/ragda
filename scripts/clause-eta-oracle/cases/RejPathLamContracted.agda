{-# OPTIONS --cubical #-}
-- The twin of AccPathLamContracted: the transport computes to `c true`, not
-- to `c false`.
module RejPathLamContracted where

open import Agda.Primitive.Cubical renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

transport : {A B : Set} → A ≡ B → A → B
transport p a = transp (λ i → p i) i0 a

data D (i : I) : Set where
  c : Bool → D i

T : D i0 → D i1
T = transport (λ i → D i)

t : T (c true) ≡ c false
t = λ _ → c true
