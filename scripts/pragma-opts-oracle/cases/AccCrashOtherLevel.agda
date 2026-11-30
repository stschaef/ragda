{-# OPTIONS -v tc.proj.like.crash:999 #-}
module AccCrashOtherLevel where
data Bool : Set where
  true false : Bool
postulate f : Bool → Bool
data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A
-- projection-like, but 999 is not the crash level.
g : {A : Set} → List A → Bool
g xs = f true
