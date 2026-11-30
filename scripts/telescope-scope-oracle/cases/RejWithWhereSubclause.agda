module RejWithWhereSubclause where

-- test/Fail/WithScopeError: the parent clause's `where` is in scope for the
-- `with` expressions but not for the with sub-clauses (agda: NotInScope y).
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

f : Nat → Nat
f n with y
  where y = suc n
f n | x = y
