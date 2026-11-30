{-# OPTIONS --allow-unsolved-metas #-}
-- f's meta is solved to `g n` (from p's type), and g calls f: a loop.  g also
-- leaves an open instance argument, so the block has an open meta.
module RejInstanceArgMutualSolved where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
postulate
  C : Set
  instance cI : {n : Nat} → C
use : ⦃ C ⦄ → Nat → Nat
use n = n
mutual
  f : Nat → Nat
  f n = _
  p : (n : Nat) → f n ≡ g n
  p n = refl
  g : Nat → Nat
  g n = use (f n)
