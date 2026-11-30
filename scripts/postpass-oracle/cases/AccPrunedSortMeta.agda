module AccPrunedSortMeta where

postulate
  M      : Set → Set
  return : ∀ {A} → A → M A
  X      : Set
  x      : X

y : M X
y = return x
