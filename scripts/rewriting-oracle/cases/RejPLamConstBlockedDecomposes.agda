{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- F (λ _ → c) ↦ U against F _m: the body _m x mentions the bound x only
-- under the meta, so reallyFree says Blocked on _m (Free/Reduce.hs:86,
-- NonLinMatch.hs:314), not a mismatch.  F _m must stay blocked: compared as
-- a neutral term, conversion decomposes F _m = F g and solves _m := g,
-- where agda postpones and reports the meta unsolved.
module RejPLamConstBlockedDecomposes where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N : Set
  U : Set
  g : N → N
  F : (N → N) → Set
  r : (c : N) → F (λ _ → c) ≡ U
{-# REWRITE r #-}
t : F _ ≡ F g
t = refl
