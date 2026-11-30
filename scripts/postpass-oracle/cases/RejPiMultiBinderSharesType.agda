module RejPiMultiBinderSharesType where

postulate
  A B : Set
  P : A → Set
  Q : B → Set
  f : (x y : _) → P x → Q y → A
