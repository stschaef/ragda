{-# OPTIONS --cubical #-}
-- The interval variable is bound after the split variable: it is transported with Δ.
module AccDeltaHBase where
open import HSBase

-- The second argument is split first, so the hcomp clause of the first has
-- the interval variable j after the split variable (in Δ).
wmr : S¹ → S¹ → S¹
wmr x base = x
wmr base (loop j) = loop j
wmr (loop i) (loop j) =
  hcomp (λ k → λ { (i = i0) → loop j
                  ; (i = i1) → loop (j ∧ k)
                  ; (j = i0) → loop i
                  ; (j = i1) → loop (i ∧ k)})
        (loop (i ∨ j))

test : flips (λ i → wmr (hbase i) (loop i)) ≡ true
test = refl
