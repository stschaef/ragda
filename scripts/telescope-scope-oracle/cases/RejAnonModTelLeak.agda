module RejAnonModTelLeak where

postulate
  X Y : Set
  f : X → Y
  P : Y → Set
  x : X

module M (x : X) where
  y = f x

module _ (open M x) where
  postulate p : P y

-- y came from the anonymous module's telescope, not its body.
postulate q : P y
