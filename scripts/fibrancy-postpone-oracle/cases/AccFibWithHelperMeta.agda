{-# OPTIONS --cubical #-}
module AccFibWithHelperMeta where

-- cubical Cubical.Data.Vec.OperationsNat: `helper : _` with a `with`.  The
-- with-function splits `Dec` while its target is still the type meta, whose
-- sort is blocked; upstream postpones the definition (CheckFunDef) until the
-- use `f n = helper` solves the meta to `Nat`.
open import Agda.Builtin.Nat

data Dec : Set where
  yes no : Dec

dec : Nat → Dec
dec zero = yes
dec (suc _) = no

f : Nat → Nat
f n = helper
  where
  helper : _
  helper with dec n
  ... | yes = n
  ... | no  = zero
