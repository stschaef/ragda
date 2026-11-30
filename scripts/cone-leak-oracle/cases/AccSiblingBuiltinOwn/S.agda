-- Binds NATURAL to its own type.
module S where
data N : Set where
  z : N
  s : N → N
{-# BUILTIN NATURAL N #-}
