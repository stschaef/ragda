module RejPrunedSortMeta where

postulate
  M      : Set → Set
  return : ∀ {A} → A → M A
  X Y    : Set
  x      : X

y : M Y
y = return x
