-- AccPropNoUnfold's twin: past the loop, a definition that is ill-typed
-- outside Prop (a Q-proof where a Y is wanted), so the file is really
-- checked and not merely survived.
{-# OPTIONS --prop #-}
module RejPropNoUnfold where

{-# TERMINATING #-}
makeloop : {P : Prop} → P → P
makeloop p = makeloop p

postulate
  P : Prop
  p : P
  Q : P → Set

data Y : Set where
  f : Q (makeloop p) → Y

g : Y → Y
g (f x) = x
