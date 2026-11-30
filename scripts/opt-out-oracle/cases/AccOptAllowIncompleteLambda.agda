{-# OPTIONS --allow-incomplete-matches #-}
module AccOptAllowIncompleteLambda where
open import Agda.Builtin.Nat
g : Nat → Nat
g = λ { zero → zero }
