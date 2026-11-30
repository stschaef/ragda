{-# OPTIONS --no-qualified-instances #-}
module RejNoQualLetArg where

postulate
  A : Set
  K : Set → Set
  a : A

module M where
  postulate instance inst : K A

postulate
  need : {{c : K A}} → A
  f    : A → {{c : K A}} → A

rej : A
rej = f (let open M in a)
