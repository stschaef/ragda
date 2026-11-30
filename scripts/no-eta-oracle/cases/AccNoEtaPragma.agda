{-# OPTIONS --no-eta-equality #-}
module AccNoEtaPragma where
open import Agda.Builtin.Equality

-- ETA_EQUALITY forces eta (Rules/Record.hs:203).
{-# ETA_EQUALITY #-}
record ⊤ : Set where

test : (x y : ⊤) → x ≡ y
test x y = refl
