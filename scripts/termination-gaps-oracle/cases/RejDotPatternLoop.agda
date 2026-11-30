-- The neighbour of `AccDotPatternEqual`: the call passes the *whole* dotted
-- index back, `suc (m + m)` against `suc .(m + m)`, so the index is equal,
-- not smaller, and `bad (t m)` calls itself with the same arguments.  It
-- really loops, and `absurd` is a closed inhabitant of the empty type.
--
-- Must-fail: let `equal t (DotP _ t')` answer `true` whatever `t` is, and
-- `suc (m + m)` vs `suc .(m + m)` becomes a descent (`isSubTerm` of the
-- constructor's argument): WRONG-ACCEPT.
module RejDotPatternLoop where

open import Agda.Builtin.Nat

data ⊥ : Set where

data T : Nat → Set where
  t : ∀ m → T (suc (m + m))

bad : ∀ {n} → T n → ⊥
bad (t m) = bad {suc (m + m)} (t m)

absurd : ⊥
absurd = bad (t 0)
