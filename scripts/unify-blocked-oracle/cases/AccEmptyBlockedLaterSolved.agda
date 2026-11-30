module AccEmptyBlockedLaterSolved where

open import Agda.Builtin.Equality

data ⊥ : Set where
data Bool : Set where true false : Bool

-- `X ≡ false` is checked for emptiness while X is a meta: the coverage
-- split's unification is blocked (UnificationStuck (Just b),
-- Coverage.hs:1063), so the IsEmpty constraint is postponed (Empty.hs:86-88)
-- until X=true solves X.
X       : Bool
X=true  : X ≡ true
X≠false : X ≡ false → ⊥
X = _
X≠false ()
X=true = refl
