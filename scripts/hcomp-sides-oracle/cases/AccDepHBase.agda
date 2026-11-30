{-# OPTIONS --cubical #-}
-- A later argument whose type mentions the split variable (delta_fill under the sides).
module AccDepHBase where
open import HSBase

-- An argument after the split variable whose type depends on it.
wmd : (x y : S¹) → Flip y → S¹
wmd base y _ = y
wmd (loop i) base _ = loop i
wmd (loop i) (loop j) _ =
  hcomp (λ k → λ { (i = i0) → loop j
                  ; (i = i1) → loop (j ∧ k)
                  ; (j = i0) → loop i
                  ; (j = i1) → loop (i ∧ k)})
        (loop (i ∨ j))

pt : (y : S¹) → Flip y → Flip y
pt y b = b

test : flips (λ i → wmd (loop i) (hbase i) (transp (λ k → Flip (hbase (i ∧ k))) (~ i) false)) ≡ true
test = refl
