module RejClauseDom where

open import Common

f : (b : Bool) → F (T b) (λ _ → Nat)
f false _ = 0
f true ()
