{-# OPTIONS --rewriting #-}
-- RewSibA's rule is visible here, an importer of RewSibA, through the module
-- that declared it.
module AccSiblingRuleImported where
open import RewSibC
open import RewSibA
t : f a ≡ b
t = refl
