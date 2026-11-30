{-# OPTIONS --safe #-}
-- Agda.Builtin.Equality.Erase is itself --with-K --safe, so a --safe
-- importer may use it.
module AccSafeImportErase where

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Erase

data Unit : Set where
  unit : Unit

test : (p : unit ≡ unit) → primEraseEquality p ≡ refl
test _ = refl
