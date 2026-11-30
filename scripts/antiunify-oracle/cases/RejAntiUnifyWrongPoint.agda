{-# OPTIONS --cubical #-}
-- Twin of AccAntiUnifyPathFamily: the strict fibre is taken over the
-- swapped point, so the family's endpoint is fibre sw (x , y), not
-- fibre sw (y , x).
module RejAntiUnifyWrongPoint where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
open import AUPrelude

postulate
  A : Set

sw : (Σ A λ _ → A) → (Σ A λ _ → A)
sw (x , y) = y , x

swe : (b : Σ A λ _ → A) → is-contr (fibre sw b)
swe (y , x) = contr (fib .fst) (fib .snd)
  where fib = strict-fibres (λ _ → (x , x)) (x , y)
