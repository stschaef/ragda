module RejTopTelWith where

open import TopTelWithBase
import TopTelWith as T

-- In the with-clause of the `where` function `va` is still S.val a.
bad : (a b c : Nat) → T.pick a b c false 1 ≡ (b + b) + c
bad a b c = refl
