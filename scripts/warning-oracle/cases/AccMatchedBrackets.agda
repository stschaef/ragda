module AccMatchedBrackets where

-- The twin of RejMismatchedBrackets: the same postulate, brackets matched.
postulate
  A : Set
  f : {{ a : A }} → A
  g : ⦃ a : A ⦄ → A
