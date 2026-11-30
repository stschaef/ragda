{-# OPTIONS --rewriting #-}
module RejOpenMeta where
postulate
  A : Set
  R : A → A → Set
  f : A → A
  g : A → A
  r : R (f _) (g _)
{-# BUILTIN REWRITE R #-}
{-# REWRITE r #-}
