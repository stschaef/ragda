{-# OPTIONS --cubical-compatible #-}
-- A --cubical-compatible data type in a module that never imports the
-- cubical primitives: its hcomp-D exists only because importPrimitiveModules
-- bound the interval builtins before this module was checked.
module PrimLocalNat where
data N : Set where
  ze : N
  su : N → N
data T : Set where
  leaf : T
  node : T → N → T
