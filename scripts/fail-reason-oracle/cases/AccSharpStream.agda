{-# OPTIONS --guardedness #-}
module AccSharpStream where
-- Guarded corecursion through `♯` is accepted, and the generated definition
-- computes: the head of the tail of `repeat true` is `true`, by refl.

open import Agda.Builtin.Coinduction

data Bool : Set where
  true false : Bool

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

data Stream (A : Set) : Set where
  _∷_ : A → ∞ (Stream A) → Stream A

repeat : {A : Set} → A → Stream A
repeat a = a ∷ ♯ repeat a

hd : {A : Set} → Stream A → A
hd (a ∷ _) = a

tl : {A : Set} → Stream A → ∞ (Stream A)
tl (_ ∷ s) = s

_ : hd (♭ (tl (repeat true))) == true
_ = refl

data D : Set where
  c : ∞ D → D

d : D
d = c (♯ d)
