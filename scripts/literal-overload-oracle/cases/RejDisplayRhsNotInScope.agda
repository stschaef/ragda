-- The right-hand side of a DISPLAY pragma is scope-checked: an unbound
-- name there is NotInScope, an error, not the InvalidDisplayForm warning.
module RejDisplayRhsNotInScope where
open import Agda.Builtin.Nat

f : Nat → Nat
f n = n

{-# DISPLAY f n = nonexistent n #-}
