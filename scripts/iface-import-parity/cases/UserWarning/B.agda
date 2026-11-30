module B where
open import Agda.Builtin.Nat public

old : Nat
old = 1
{-# WARNING_ON_USAGE old "old is deprecated" #-}

new : Nat
new = 2
