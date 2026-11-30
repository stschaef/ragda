{-# OPTIONS --cubical #-}
-- A point constructor of an indexed HIT (no boundary; refused before the port because the family has path constructors).
module AccIxHITTranspPoint where
open import IxHITTransp

test : field' (transp (λ i → V (ua notEquiv i) true) i0 (pt false)) ≡ true
test = refl
