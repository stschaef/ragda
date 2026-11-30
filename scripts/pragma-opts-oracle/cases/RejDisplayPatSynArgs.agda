module RejDisplayPatSynArgs where
data D : Set where
  c : D
pattern p = c
postulate L : D → Set
-- p takes no argument: BadArgumentsToPatternSynonym.
{-# DISPLAY L (p c) = L c #-}
