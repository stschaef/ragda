-- An eta-record constructor pattern is not a proper match
-- (properlyMatching, TypeChecking/Patterns/Match.hs:430), so `h`'s second
-- argument is `++`, not `Mixed`; `h n` stays stuck in D's constructor type.
-- Needs conPRecord set by the LHS checker (Rules/LHS.hs:1542).
module AccRecPatNotMatch where

open import Agda.Builtin.Nat

record _×_ (A B : Set₁) : Set₁ where
  constructor _,_
  field
    fst : A
    snd : B

h : Nat → Set × Set → Set
h zero    (A , B) = A
h (suc n) (A , B) = B

data D (n : Nat) : Set where
  c : h n (D n , D n) → D n
