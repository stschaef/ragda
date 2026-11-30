module Main where

open import Lib

-- The strings `Lib` made while it was checked as an import: the ones it
-- makes as the module named on the command line, and agda's.
_ : s1 ≡ "aTwob\nc"
_ = refl

_ : s2 ≡ "other Inner.secret"
_ = refl

_ : s3 ≡ "s2"
_ = refl

_ : s4 ≡ "Inner.Box/_+_"
_ = refl
