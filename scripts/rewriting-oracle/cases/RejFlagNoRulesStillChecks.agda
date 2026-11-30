{-# OPTIONS --rewriting #-}
-- The flag must not make conversion more lenient by itself.
module RejFlagNoRulesStillChecks where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
t : 2 + 2 ≡ 5
t = refl
