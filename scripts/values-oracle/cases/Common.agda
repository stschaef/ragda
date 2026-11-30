module Common where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Bool public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Sigma public

data Empty : Set where
record Unit : Set where
  constructor tt

T : Bool → Set
T true = Unit
T false = Empty

pair : Set → Set → Set
pair A B = Σ A (λ _ → B)

-- `k` duplicates its first field; without sharing `fst (d n)` is
-- exponential in `n`.
k : pair Nat Nat → pair Nat Nat
k (a , b) = (a + a , b)

d : Nat → pair Nat Nat
d zero = (1 , 0)
d (suc n) = k (d n)

-- unary arithmetic by matching (no builtin fast path in `double`).
double : Nat → Nat
double zero = zero
double (suc n) = suc (suc (double n))

half : Nat → Nat
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

-- A partially applied clause (`CompiledClause/Match.hs:87`) and a
-- function value applied many times.
add3 : Nat → Nat → Nat → Nat
add3 zero y z = y + z
add3 (suc x) y z = suc (add3 x y z)

iter : Nat → (Nat → Nat) → Nat → Nat
iter zero f x = x
iter (suc n) f x = f (iter n f x)

record R : Set where
  constructor mk
  field
    one : Nat
    two : Bool
open R public

swap : R → R
swap r = mk (one r + 1) (two r)
