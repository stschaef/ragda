{-# OPTIONS --rewriting #-}
-- A rule declared in an import fires here.
module AccImportedRule where
open import Agda.Builtin.Equality
open import RewLibRule
t : f z ≡ s z
t = refl
