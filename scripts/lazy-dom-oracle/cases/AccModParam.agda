module AccModParam where

open import Common

module M (A : Set) (B : A → Set) where
  K : Set
  K = (a : A) → B a → B a
open M Bool T
k : K
k true t = t
k false ()
