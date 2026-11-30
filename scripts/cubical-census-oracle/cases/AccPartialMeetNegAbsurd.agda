{-# OPTIONS --cubical #-}
module AccPartialMeetNegAbsurd where

open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMin to _∧_)

sysV : (i : I) → Partial (i ∧ ~ i) Set₁
sysV i = λ { () }
