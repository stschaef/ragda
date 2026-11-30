module RejUpdateAlienRealIllTyped where

data Bool : Set where
  true false : Bool

record D : Set where
  field x : Bool

u : D → D
u d = record d { z = true ; x = D }
