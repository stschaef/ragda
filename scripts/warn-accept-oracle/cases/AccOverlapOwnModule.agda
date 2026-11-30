module AccOverlapOwnModule where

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

  -- The twin of RejOverlapOtherModuleIgnored: in the instance's module the
  -- pragma takes effect.
  {-# OVERLAPS Cb #-}

open I

test : List (List Nat)
test = c
