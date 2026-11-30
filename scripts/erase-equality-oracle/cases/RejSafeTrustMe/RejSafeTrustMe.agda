{-# OPTIONS --safe #-}
-- test/Fail/SafeFlagPrimTrustMe-2.agda, used: Agda.Builtin.TrustMe is not
-- --safe (it postulates unsafePrimTrustMe), so [CoInfectiveImport].
module RejSafeTrustMe where

open import Agda.Builtin.Equality
open import Agda.Builtin.TrustMe

postulate-free : {A : Set} {x y : A} → x ≡ y
postulate-free = primTrustMe
