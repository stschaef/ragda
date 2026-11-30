module RejBlockerAll where
open import BlockTCLib
-- Twin of AccBlockerAll: the woken tactic answers 7, not 3.
macro
  waitAll : Term → TC ⊤
  waitAll hole = inferType hole >>= λ where
    (meta m _) → blockTC (blockerAll (blockerAny (blockerMeta m ∷ []) ∷ blockerMeta m ∷ []))
    (def (quote Nat) []) → unify hole (lit (nat 7))
    _ → typeError (strErr "waitAll: not Nat" ∷ [])

t : first waitAll 3 ≡ 3
t = refl
