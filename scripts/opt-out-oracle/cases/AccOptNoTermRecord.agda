{-# OPTIONS --no-termination-check #-}
module AccOptNoTermRecord where
open import Agda.Builtin.Nat
record R : Set where
  coinductive
  field
    hd : Nat
    tl : R
open R
f : Nat → R
hd (f n) = n
tl (f n) = f n
g : Nat → Nat
g n = g n
