-- primLockUniv reduces to the sort LockUniv, which is not Set.  A reduction
-- to the wrong sort (or none) is caught here only if it is not equal to Set.
module RejLockUnivIsSet where

open import Agda.Builtin.Equality

primitive
  primLockUniv : Set₁

_ : primLockUniv ≡ Set
_ = refl
