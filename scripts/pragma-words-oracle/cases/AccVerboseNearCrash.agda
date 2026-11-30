{-# OPTIONS -v tc.proj.like.crash:999 #-}
module AccVerboseNearCrash where
data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A
tail : {A : Set} → List A → List A
tail [] = []
tail (x ∷ xs) = xs
