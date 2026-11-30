-- The failing definition comes after ones that leave metavariables solved
-- and a definition in the signature; the body names what they defined.
module RejSecondOfTwo where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

id : {A : Set} → A → A
id x = x

two : Nat
two = id (id 2)

bad : two ≡ 3
bad = refl
