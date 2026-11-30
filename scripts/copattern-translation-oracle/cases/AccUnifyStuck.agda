-- The unifier eta-expands an equation whose side is a stuck copattern
-- definition (`shouldProject`, LHS/Unify.hs:446, reads usesCopatterns).
module AccUnifyStuck where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_

dup : Nat → Nat × Nat
dup x = record { fst = x ; snd = x }

data D : Nat × Nat → Set where
  d : (n : Nat) → D (n , n)

g : (n : Nat) → D (dup n) → Nat
g n (d .n) = n

t : (n : Nat) → g n (d n) ≡ n
t n = refl
