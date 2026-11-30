module AccDisplayPatSyn where
data D : Set where
  c : D
  g : D → D
pattern p = c
pattern q x = g x
postulate L : D → Set
{-# DISPLAY L p = L c #-}
{-# DISPLAY L (q p) = L c #-}
{-# DISPLAY p = c #-}
