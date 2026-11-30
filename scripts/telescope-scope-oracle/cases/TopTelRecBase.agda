module TopTelRecBase where

-- Helper of the {Acc,Rej}TopTelRecord rows (not a row itself).
record Pack (A : Set) : Set where
  constructor pack
  field
    pt  : A
    alt : A
