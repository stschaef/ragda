{-# OPTIONS --rewriting #-}
-- F x x ↦ U is blocked, not a mismatch, on F _X _Y: telling _X and _Y apart
-- needs their solutions (NonLinMatch.hs `equal`'s Left).  F _X _Y must stay
-- blocked rather than be compared as a neutral term, which would solve
-- _X := a and _Y := b by decomposing F; agda leaves both unsolved.
module RejNonLinearBlockedDecomposes where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N : Set
  a b : N
  U : Set
  F : N → N → Set
  r : ∀ x → F x x ≡ U
{-# REWRITE r #-}
t : F _ _ ≡ F a b
t = refl
