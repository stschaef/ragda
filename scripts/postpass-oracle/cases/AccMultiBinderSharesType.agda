module AccMultiBinderSharesType where

postulate
  A : Set
  P : A → Set

g : A → A → A
g = λ (x y : _) → x

f = λ (x y z : _) → P x
