{-# OPTIONS -v tc:1000 -v tc.proj:5 #-}
module AccVerboseCrashOverridden where
data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A
tail : {A : Set} → List A → List A
tail [] = []
tail (x ∷ xs) = xs
