module AccWarningOnUsage where

open import Agda.Builtin.Equality

-- WARNING_ON_USAGE: every later use of `old` is a benign UserWarning.
id : {A : Set} → A → A
id x = x

old = id

{-# WARNING_ON_USAGE old "Deprecated: use id" #-}

_ : {A : Set} {x : A} → old x ≡ x
_ = refl
