{-# OPTIONS --rewriting #-}
module RejImportedRuleWrong where
open import Agda.Builtin.Equality
open import RewLibRule
t : f z ≡ z
t = refl
