-- `primFromNeg` has no `ensureInScope`: FROMNEG bound to a name that is
-- only reachable qualified is still used for a negative literal.
module AccFromNegNotInScope where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Int : Set where
  pos : Nat → Int
  neg : Nat → Int

module M where
  fromNeg : Nat → Int
  fromNeg = neg

{-# BUILTIN FROMNEG M.fromNeg #-}

thm : -3 ≡ neg 3
thm = refl
