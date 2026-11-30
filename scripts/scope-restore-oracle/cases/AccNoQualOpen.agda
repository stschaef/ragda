{-# OPTIONS --no-qualified-instances #-}
module AccNoQualOpen where

postulate
  A : Set
  K : Set → Set
  a : A

module M where
  postulate instance inst : K A

postulate
  need : {{c : K A}} → A
  f    : A → {{c : K A}} → A

open M
acc : A
acc = f a
