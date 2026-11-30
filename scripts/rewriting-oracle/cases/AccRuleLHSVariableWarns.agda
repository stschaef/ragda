{-# OPTIONS --rewriting #-}
-- Succeed/Issue1980: REWRITE refl has a variable left-hand side
-- (LHSNotDefinitionOrConstructor), a warning only.
module AccRuleLHSVariableWarns where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
{-# REWRITE refl #-}
