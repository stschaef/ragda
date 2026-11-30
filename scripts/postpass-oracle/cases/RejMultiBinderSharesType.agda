module RejMultiBinderSharesType where

postulate
  A B : Set

g : A → B → A
g = λ (x y : _) → x
