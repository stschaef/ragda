{-# OPTIONS --cubical #-}
-- The paths argument compares `Path (fibre sw (sw (_g b))) …` with
-- `centre ≡ t'`: PathP's family is a stuck dependent argument, and
-- antiUnify's Lam arm keeps it a Σ type so the endpoint solves `_g`.
module AccAntiUnifyPathFamily where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
open import AUPrelude

postulate
  A B : Set

sw : (Σ A λ _ → B) → (Σ B λ _ → A)
sw (x , y) = y , x

swe : (b : Σ B λ _ → A) → is-contr (fibre sw b)
swe (y , x) = contr (fib .fst) (fib .snd)
  where fib = strict-fibres _ (y , x)
