{-# OPTIONS --cubical #-}
-- As AccIxHITTranspField, with the field not transported.
module RejIxHITTranspField where
open import IxHITTransp

test : (j : I) → field' (transp (λ i → V (ua notEquiv i) true) i0 (lp false j)) ≡ false
test j = refl
