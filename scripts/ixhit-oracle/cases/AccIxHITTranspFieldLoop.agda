{-# OPTIONS --cubical #-}
-- As AccIxHITTranspField, read through the circle: the loop survives.
module AccIxHITTranspFieldLoop where
open import IxHITTransp

test : flips (λ j → vS (transp (λ i → V (ua notEquiv i) (tt' i)) i0 (lp false j))) ≡ true
test = refl
