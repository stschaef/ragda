-- The constraint `g (b 0) ≡ 0` is left by `c`; the error is raised when a
-- later member of the block solves `b`.  It is printed with `c`'s frame,
-- which only a check of the whole block records.  (test/Fail/Issue3027.)
module RejMutualSibling where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

g : Bool → Nat
g false = 1
g true  = 0

mutual
  b : Nat → Bool
  b = _

  c : g (b 0) ≡ 0
  c = refl

  solve : b ≡ λ _ → false
  solve = refl
