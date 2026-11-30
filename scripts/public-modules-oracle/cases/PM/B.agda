module PM.B where

data T : Set where
  t : T

module Inner where
  u : T
  u = t
