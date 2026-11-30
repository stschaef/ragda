module RejTopGenLet where

open import GTLBase
import TopGenLet as T

-- The copy's argument is l, and the term added is k: not the other way round.
bad : (k n : Nat) (q : Q n) → T.d k q ≡ (k + k) + n
bad k n q = refl
