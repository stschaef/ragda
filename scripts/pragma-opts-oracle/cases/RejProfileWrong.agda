{-# OPTIONS --profile=all #-}
module RejProfileWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
bad : 2 + 2 ≡ 5
bad = refl
