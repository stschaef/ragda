{-# OPTIONS --cubical #-}
-- Twin of AccAntiUnifyPathFamily with a map that has no inverse:
-- sw (_g b) = b forces y = x.
module RejAntiUnifyNotInvertible where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
open import AUPrelude

postulate
  A : Set

sw : (Σ A λ _ → A) → (Σ A λ _ → A)
sw (x , y) = y , y

swe : (b : Σ A λ _ → A) → is-contr (fibre sw b)
swe (y , x) = contr (fib .fst) (fib .snd)
  where fib = strict-fibres _ (y , x)
