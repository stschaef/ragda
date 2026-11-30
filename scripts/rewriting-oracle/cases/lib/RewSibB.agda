{-# OPTIONS --rewriting #-}
-- Does not import RewSibA, so f a ≡ b does not hold here: agda rejects this
-- module, and so must ragda even when RewSibA was checked first in the same
-- run (RejSiblingRuleLeak).
module RewSibB where
open import RewSibC
t : f a ≡ b
t = refl
