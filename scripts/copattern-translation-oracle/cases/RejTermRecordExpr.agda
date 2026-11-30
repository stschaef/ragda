-- A record expression whose field calls the function on an unrelated
-- argument does not terminate; the translation to copatterns must not make
-- the termination checker accept it.
module RejTermRecordExpr where

open import Agda.Builtin.Nat

record R : Set where
  field
    hd : Nat
    tl : Nat → Nat
open R

f : Nat → R
f n = record { hd = n ; tl = λ m → hd (f (suc m)) }
