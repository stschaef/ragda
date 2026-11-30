module RecUpdateBase where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

record R : Set where
  field
    x y : Nat
open R public

r : R
r = record { x = 1 ; y = 2 }

-- A hidden field nothing else determines.
record H : Set where
  field
    {k} : Nat
    m   : Nat
open H public

h : H
h = record { k = 7 ; m = 3 }

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ public

data Is1 : Nat → Set where
  is1 : Is1 1
