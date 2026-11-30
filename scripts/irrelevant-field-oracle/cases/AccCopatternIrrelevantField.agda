-- Twin of RejCopatternIrrelevantVar: the irrelevant argument goes only to
-- the irrelevant field (Succeed/Issue3309's shape).
module AccCopatternIrrelevantField where

data Bool : Set where
  true false : Bool

record P : Set where
  field
    fst  : Bool
    .snd : Bool
open P

ok : Bool → .Bool → P
ok a b .fst = a
ok a b .snd = b
