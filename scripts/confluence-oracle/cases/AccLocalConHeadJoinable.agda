{-# OPTIONS --rewriting --local-confluence-check #-}
-- Two rules on the constructor suc that overlap at the top; the pair
-- suc zero joins at zero.
module AccLocalConHeadJoinable where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data Z : Set where
  zero : Z
  suc : Z → Z
postulate
  r1 : suc zero ≡ zero
  r2 : (x : Z) → suc x ≡ x
{-# REWRITE r1 r2 #-}
