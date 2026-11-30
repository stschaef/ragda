module RejOverlapOtherModuleIgnored where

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

-- The pragma is outside the instance's module: a warning, and NO overlap
-- mode is set, so the instances below stay ambiguous.
module M where
  {-# OVERLAPS I.Cb #-}

open I

test : List (List Nat)
test = c
