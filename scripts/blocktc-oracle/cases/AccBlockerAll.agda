module AccBlockerAll where
open import BlockTCLib
-- blockerAll / blockerAny over the hole's type meta, decoded as lists.
macro
  waitAll : Term → TC ⊤
  waitAll hole = inferType hole >>= λ where
    (meta m _) → blockTC (blockerAll (blockerAny (blockerMeta m ∷ []) ∷ blockerMeta m ∷ []))
    (def (quote Nat) []) → unify hole (lit (nat 7))
    _ → typeError (strErr "waitAll: not Nat" ∷ [])

t : first waitAll 3 ≡ 7
t = refl
