{-# OPTIONS --no-positivity-check #-}
module RejNoPositivityWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data D : Set where
  lam : (D → D) → D
bad : 1 ≡ 2
bad = refl
