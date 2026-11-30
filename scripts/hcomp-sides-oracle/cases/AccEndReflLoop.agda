{-# OPTIONS --cubical #-}
-- The i1 face of the clause.
module AccEndReflLoop where
open import HSBase

test : flips (λ j → wm (loop i1) (reflLoop j)) ≡ true
test = refl
