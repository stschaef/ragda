-- expect: bare
-- The callee is written twice in the clause: which occurrence a call is
-- cannot be told apart here, so the body is not printed.
module RejTermTwice where

open import Agda.Builtin.Nat

f : Nat → Nat
f n = f n + f (suc n)
