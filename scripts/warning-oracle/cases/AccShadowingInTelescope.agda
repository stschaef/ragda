{-# OPTIONS -WShadowingInTelescope #-}
module AccShadowingInTelescope where

open import Agda.Builtin.Equality

-- Repeated binders: ShadowingInTelescope, opt-in and benign
-- (Scope/Monad.hs:185).  The *last* binder is the one in scope.
k : Set → Set → Set
k = λ x x → x

postulate
  A B : Set

_ : k A B ≡ B
_ = refl

data D (a a : Set) : Set where
