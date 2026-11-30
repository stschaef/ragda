-- Copattern definition: the clause for the relevant field may not use an
-- irrelevant argument.
module RejCopatternIrrelevantVar where

data Bool : Set where
  true false : Bool

record P : Set where
  field
    fst  : Bool
    .snd : Bool
open P

bad : .Bool → P
bad b .fst = b
bad b .snd = b
