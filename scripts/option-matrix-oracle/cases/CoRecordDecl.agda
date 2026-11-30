module CoRecordDecl where

record Stream (A : Set) : Set where
  coinductive
  field
    hd : A
    tl : Stream A
