module AccClauseDom where

open import Common

f : (b : Bool) → F (T b) (λ _ → Nat)
f false ()
f true _ = 0
