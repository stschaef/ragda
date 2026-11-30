{-# OPTIONS --rewriting #-}
module RejOpenMetaArg where
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}
postulate
  A : Set
  F : A → A
  C : A
a : A → A
a x = _
postulate
  r : ∀ x → F (a x) ≡ C
{-# REWRITE r #-}
