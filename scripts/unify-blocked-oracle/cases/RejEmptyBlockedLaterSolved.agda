module RejEmptyBlockedLaterSolved where

open import Agda.Builtin.Equality

data ⊥ : Set where
data Bool : Set where true false : Bool

-- The postponed emptiness check is really re-run: X is solved to false, so
-- `X ≡ false` is not empty.
X        : Bool
X=false  : X ≡ false
X≠false  : X ≡ false → ⊥
X = _
X≠false ()
X=false = refl
