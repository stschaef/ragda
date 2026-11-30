module RejSigThenBody where

postulate
  A : Set
  K : Set → Set
  a : A

module M (x : A) where
  postulate instance inst : K A

postulate
  need : {X : Set} {{c : K X}} → X → X
  f    : A → {{c : K A}} → A
  pair : {X : Set} → X → X → X
  g    : {X : Set} {{c : K X}} → X → X
  need0 : {X : Set} {{c : K X}} → X

rej : let open M a in A
rej = f a
