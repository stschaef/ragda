module AccNonTermCopattern where
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma

T : Bool → Set
T true  = Bool
T false = Bool

-- `fst (test f) = fst (test f)` is published before the second clause is
-- checked, whose type `T (fst (test f))` is reduced; under NON_TERMINATING
-- the first clause must not be unfolded there (it was, for ever:
-- Succeed/NonTerminatingClauseInDefByCopatterns).
test : (∀ b → T b) → Σ Bool T
{-# NON_TERMINATING #-}
fst (test f) = fst (test f)
snd (test f) = f (fst (test f))
