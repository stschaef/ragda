-- The ambiguity is between a **record** constructor and a **data**
-- constructor, so stage 2 has to accept a `Record` as the target's `Defn` and
-- not only a `Datatype`.  This is `isDataOrRecord`'s second arm.
module AccRecordCon where

data D : Set where
  c : D

record R : Set where
  constructor c

r : R
r = c

d : D
d = c
