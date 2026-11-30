module AccInferInstanceParam where

open import PostInferInst

check : C.k (P.i (f 3 7)) ≡ 3
check = refl
