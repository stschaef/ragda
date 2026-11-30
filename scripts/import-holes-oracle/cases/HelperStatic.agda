module HelperStatic where
open import Agda.Builtin.Nat public

idN : Nat → Nat
idN n = n
{-# STATIC idN #-}
