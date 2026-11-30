{-# OPTIONS --allow-unsolved-metas #-}
-- The importer has the flag too, and a hole of its own.
module Main where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Mid

p : hole ≡ hole
p = refl

q : (n : Nat) → under n ≡ under n
q n = refl

r : two ≡ suc hole
r = mid

mine : Nat
mine = {!!}
