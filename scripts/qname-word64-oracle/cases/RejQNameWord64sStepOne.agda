module RejQNameWord64sStepOne where

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Word
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection

postulate A B : Set

w : Name → Nat
w x = primWord64ToNat (fst (primQNameToWord64s x))

-- agda: B is NameId 4 (the module is 0, A is 2; the supply steps by 2).
-- A supply stepping by 1 would say 2.
_ : w (quote B) ≡ 2
_ = refl
