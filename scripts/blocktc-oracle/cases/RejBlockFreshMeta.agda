module RejBlockFreshMeta where
open import BlockTCLib
-- The tactic blocks on a meta it created itself: stripFreshMeta makes the
-- blocker neverUnblock, so the constraint is never woken.
macro
  fresh : Term → TC ⊤
  fresh hole = newMeta (quoteTerm Nat) >>= λ where
    (meta m _) → blockOnMeta m
    _ → unify hole (lit (nat 0))

t : Nat
t = fresh
