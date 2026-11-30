{-# OPTIONS -WShadowingInTelescope #-}
module RejShadowingInTelescope where

open import Agda.Builtin.Equality

-- The twin: keeping the local-variable list as a cons list (AssocList.insert)
-- must not make the *first* binder the one in scope.
k : Set → Set → Set
k = λ x x → x

postulate
  A B : Set

_ : k A B ≡ A
_ = refl
