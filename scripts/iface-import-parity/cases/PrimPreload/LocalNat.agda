{-# OPTIONS --cubical-compatible #-}
-- Never imports the cubical primitives: its hcomp-D exists only because
-- importPrimitiveModules bound the interval builtins first, and its image
-- has to carry it.
module LocalNat where

data N : Set where
  ze : N
  su : N → N
