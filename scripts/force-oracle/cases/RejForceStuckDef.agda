-- A postulate is neutral (not a datatype or record): stuck.
module RejForceStuckDef where
open import Agda.Builtin.Strict
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

postulate p : Nat

t : primForce p suc ≡ suc p
t = refl
