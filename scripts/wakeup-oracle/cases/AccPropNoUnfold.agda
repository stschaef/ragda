-- Succeed/Issue4122: a {-# TERMINATING #-} loop into Prop.
-- unfoldDefinitionStep does not unfold a definition whose type is in Prop
-- (`prp == Right True`, Reduce.hs:741), so normalising the constructor
-- telescope terminates.  (Succeed/Issue4120 is the same loop, reached only
-- once the end-of-declaration wake retries its constraint.)
{-# OPTIONS --prop #-}
module AccPropNoUnfold where

{-# TERMINATING #-}
makeloop : {P : Prop} → P → P
makeloop p = makeloop p

postulate
  P : Prop
  p : P
  Q : P → Set

record X : Set where
  field
    f : Q (makeloop p)

data Y : Set where
  f : Q (makeloop p) → Y
