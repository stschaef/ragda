module RejTopTelWithClause where

open import TopTelWithBase
import TopTelWith as T

-- In a clause with patterns `va` is S.val a, not S.val b or S.val c.
bad : (a b c : Nat) → T.pick a b c true zero ≡ c + c
bad a b c = refl
