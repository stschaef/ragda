{-# OPTIONS --no-termination-check #-}
module AccOptNoTermImportFine where
open import HelperFine
open import Agda.Builtin.Nat
g : Nat → Nat
g n = g (HelperFine.f n)
