module RejBlockNotCaught where
open import BlockTCLib
-- blockTC is an UnquoteError, not a TCErr: catchTC does not catch it.  If it
-- did, the handler would answer 4 and the program would check.
macro
  t4 : Term → TC ⊤
  t4 hole = catchTC (byNat' 5 hole) (unify hole (lit (nat 4)))

t : first t4 3 ≡ 4
t = refl
