{-# OPTIONS --rewriting #-}
-- A rule is used only by modules that import (transitively) the module that
-- declared it (#4343, getFilteredGlobalRewriteRulesFor).  RewSibA's rule must
-- not leak into RewSibB, checked after it in the same cone.
module RejSiblingRuleLeak where
open import RewSibA
open import RewSibB
