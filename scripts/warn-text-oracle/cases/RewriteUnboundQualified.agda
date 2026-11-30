{-# OPTIONS --rewriting #-}
module RewriteUnboundQualified where

-- VariablesNotBoundByLHS for a rule that is not defined in the module the
-- pragma is in: the body and the `CheckPragma` frame spell the name as the
-- scope has it (`M.rew`, and plain `rew2` once the module is opened).
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}

postulate f : Nat → Nat

module M where
  postulate rew : (n m : Nat) → f n ≡ n

module N where
  postulate rew2 : (n m : Nat) → f (suc n) ≡ n

{-# REWRITE M.rew #-}

open N
{-# REWRITE rew2 #-}
