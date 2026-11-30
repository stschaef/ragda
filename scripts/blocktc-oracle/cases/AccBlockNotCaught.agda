module AccBlockNotCaught where
open import BlockTCLib
-- Twin of RejBlockNotCaught: the block escapes catchTC, the tactic is
-- postponed, and its re-run answers 5.
macro
  t4 : Term → TC ⊤
  t4 hole = catchTC (byNat' 5 hole) (unify hole (lit (nat 4)))

t : first t4 3 ≡ 5
t = refl
