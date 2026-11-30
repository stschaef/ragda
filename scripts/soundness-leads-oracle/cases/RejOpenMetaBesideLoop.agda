{-# OPTIONS --allow-unsolved-metas #-}
-- A genuine loop next to an open meta: still the loop's verdict.
module RejOpenMetaBesideLoop where
open import Agda.Builtin.Nat
f : Nat → Nat
f zero = _
f (suc n) = f (suc n)
