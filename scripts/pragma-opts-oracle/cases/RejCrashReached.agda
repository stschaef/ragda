{-# OPTIONS -v tc.proj.like.crash:1000 #-}
module RejCrashReached where
data Bool : Set where
  true false : Bool
postulate f : Bool → Bool
data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A
-- projection-like in the list argument: agda crashes (internal error).
g : {A : Set} → List A → Bool
g xs = f true

