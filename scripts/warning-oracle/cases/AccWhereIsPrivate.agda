{-# OPTIONS -WUnknownFixityInMixfixDecl #-}
module AccWhereIsPrivate where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- An anonymous where block is checked as `private` (issue #2889): its mixfix
-- `_^_` is not an UnknownFixityInMixfixDecl, the top-level `_+'_` is.
_+'_ : Nat → Nat → Nat
m +' n = m + n

cube : Nat → Nat
cube x = x ^ 3
  where
  _^_ : Nat → Nat → Nat
  m ^ zero  = 1
  m ^ suc n = m * (m ^ n)

_ : cube 2 ≡ 8
_ = refl
