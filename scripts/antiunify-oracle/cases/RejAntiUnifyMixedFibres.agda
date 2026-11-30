{-# OPTIONS --cubical #-}
-- Twin of AccAntiUnifyPathFamily: centre and paths come from strict fibres
-- over different points, so the paths' family cannot match the centre's.
module RejAntiUnifyMixedFibres where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
open import AUPrelude

postulate
  A : Set

sw : (Σ A λ _ → A) → (Σ A λ _ → A)
sw (x , y) = y , x

swe : (b : Σ A λ _ → A) → is-contr (fibre sw b)
swe (y , x) = contr (fib .fst) (fib' .snd)
  where fib = strict-fibres _ (y , x)
        fib' = strict-fibres _ (x , y)
