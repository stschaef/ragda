module RejNonCovEquated where
open import Agda.Builtin.Bool
-- Two partial functions stuck at their missing cases are not equated.
data Unit : Set where
  tt : Unit
{-# NON_COVERING #-}
F : Bool → Set
F true = Unit
{-# NON_COVERING #-}
G : Bool → Set
G true = Unit
cast : F false → G false
cast x = x
