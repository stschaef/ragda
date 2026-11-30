module OverlapOtherModule where

-- UselessPragma: an OVERLAPS pragma outside the module of the instance it
-- names (Rules/Decl.hs:853), with the name spelled by the scope in the body
-- and in the CheckPragma frame.  The second pragma is in the right module
-- and prints nothing.
open import Agda.Builtin.List
open import Agda.Builtin.Nat

record C (A : Set) : Set where
  field c : A

open C ⦃ ... ⦄

module I where
  postulate instance
    Ca : C (List (List Nat))
    Cb : ∀ {A} → C (List (List A))
    Cc : ∀ {A} → C (List A)

  {-# OVERLAPS Cb #-}

module M where
  {-# OVERLAPS I.Cb #-}

open I

test : List (List Nat)
test = c
