module AccCoverStuckThenSplit where

open import Agda.Builtin.Equality

data Bool : Set where
  true false : Bool

h : Bool → Bool
h true  = true
h false = false

data D : Bool → Set where
  d : D true

-- A split on the `D (h b)` argument is stuck (`true ≟ h b`) until `b` is
-- split; `altM1` moves on to `b` (Coverage.hs:508), and then both are fine.
g : (b : Bool) → D (h b) → Bool
g true  d = false
g false ()

test : g true d ≡ false
test = refl
