{-# OPTIONS --allow-unsolved-metas #-}
-- Open metas of an imported module checked under --allow-unsolved-metas
-- become postulates (openMetasToPostulates, Imports.hs:1521-1534,
-- MetaVars.hs:1958), so the module has an importable interface.
module Lib where

open import Agda.Builtin.Nat

hole : Nat
hole = {!!}

other : Nat
other = {!!}

-- A meta under a binder: the postulate takes the context as arguments.
under : Nat → Nat
under n = {!!}

two : Nat
two = suc hole
