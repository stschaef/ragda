{-# OPTIONS --guardedness --cubical #-}
module AccCoinductivePath where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

record Stream (A : Set) : Set where
  coinductive
  constructor _,_
  field
    head : A
    tail : Stream A

open Stream

postulate X : Set
postulate x0 : X

c : Stream X
head c = x0
tail c = c

g : c ≡ c
head (g i) = x0
tail (g i) = g i
