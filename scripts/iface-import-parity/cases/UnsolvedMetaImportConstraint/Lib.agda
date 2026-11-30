{-# OPTIONS --allow-unsolved-metas #-}
-- A leftover *constraint* (`?0 + 1 = 2`), not only an open meta: nothing is
-- turned into a postulate (upstream clears the constraints, Imports.hs:1531;
-- this port does not vouch for them), and cold and warm must still agree.
module Lib where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

eq : {!!} + 1 ≡ 2
eq = refl
