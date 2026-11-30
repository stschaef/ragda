module AccBlockThenSolve where
open import BlockTCLib
-- The hole's type is a meta when the tactic first runs; `3` solves it, and
-- the woken tactic answers 5.
t : first byNat 3 ≡ 5
t = refl
