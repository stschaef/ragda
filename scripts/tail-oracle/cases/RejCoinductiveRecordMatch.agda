{-# OPTIONS --guardedness #-}
module RejCoinductiveRecordMatch where

open import Agda.Builtin.Equality

record U : Set where
  coinductive
  constructor inn
  field
    out : U
open U

u : U
out u = u

eq : (x : U) → x ≡ inn (out x)
eq (inn y) = refl

equ : u ≡ inn u
equ = eq u
