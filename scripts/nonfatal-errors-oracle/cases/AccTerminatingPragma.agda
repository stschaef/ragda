module AccTerminatingPragma where
open import Agda.Builtin.Nat
{-# TERMINATING #-}
loop : Nat → Nat
loop x = loop x
