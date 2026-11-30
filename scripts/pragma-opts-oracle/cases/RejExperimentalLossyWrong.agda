{-# OPTIONS --experimental-lossy-unification #-}
module RejExperimentalLossyWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
bad : 3 + 4 ≡ 2 + 4
bad = refl
