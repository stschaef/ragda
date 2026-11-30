{-# OPTIONS --rewriting #-}
-- Fail/Issue3846: a rule headed by a datatype (Nat ↦ Bool) is dropped, so
-- 0 is not a Bool.
module RejRuleHeadTypeConstructor where
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
{-# BUILTIN REWRITE _≡_ #-}
postulate rew : Nat ≡ Bool
{-# REWRITE rew #-}
0' : Bool
0' = 0
