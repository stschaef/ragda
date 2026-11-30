module AccNonTermLoop where
open import Agda.Builtin.Nat
{-# NON_TERMINATING #-}
f : Nat → Nat
f n = f n
