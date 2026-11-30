{-# OPTIONS --no-qualified-instances #-}
module AccNoQualLetInner where

postulate
  A : Set
  K : Set → Set
  a : A

module M where
  postulate instance inst : K A

postulate
  need : {{c : K A}} → A
  f    : A → {{c : K A}} → A

acc : A
acc = let open M in need
