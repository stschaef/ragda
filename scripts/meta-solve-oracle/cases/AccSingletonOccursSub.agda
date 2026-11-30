{-# OPTIONS --cubical #-}
-- `Sub Nat i1 (λ _ → 42)` has the one inhabitant `inS 42`, so
-- isSingletonType's `subtype` arm (Records.hs) lets the occurs check
-- replace `z` and solve X := F (inS 42).  Succeed/Issue6073.
module AccSingletonOccursSub where

open import Agda.Builtin.Cubical.Sub
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat

“unit” : _
“unit” = Sub Nat i1 λ ._ → 42

refl : ∀ {l} {A : Set l} {x : A} → PathP (λ i → A) x x
refl {x = x} i = x

bla7 : (F : “unit” → Set) →
  let X : Set
      X = _
  in (z : “unit”) → PathP (λ i → Set) X (F z)
bla7 F z = refl
