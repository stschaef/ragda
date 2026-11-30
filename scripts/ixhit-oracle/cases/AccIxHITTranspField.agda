{-# OPTIONS --cubical #-}
-- The path constructor has a field of the parameter, transported along ua not.
module AccIxHITTranspField where
open import IxHITTransp

test : (j : I) → field' (transp (λ i → V (ua notEquiv i) true) i0 (lp false j)) ≡ true
test j = refl
