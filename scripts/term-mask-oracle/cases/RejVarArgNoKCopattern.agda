-- RejVarArgNoK behind a copattern projection: argumentMasksForPath's
-- `(d : path')` branch (Termination/TermCheck.hs) computes the masks of the
-- arguments AFTER `.go` from the projection's own type, and the third one is
-- declared at the variable type `X`, so --without-K masks it.  `c y` then
-- gives no descent and the block is rejected.  Unmasking the arguments after
-- a projection would accept it.
{-# OPTIONS --without-K #-}
module RejVarArgNoKCopattern where

data D : Set where
  c : D -> D

data Id (A : Set) : Set -> Set1 where
  refl : Id A A

postulate p : Id D D

record R : Set1 where
  field go : (X : Set) -> Id D X -> X -> D
open R

r : R
r .go .D refl (c y) = r .go D p y
r .go .D refl y = y
