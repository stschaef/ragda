module WarmApplied where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module M where
  postulate
    comm : ∀ n m → n + m ≡ m + n
    P    : Nat → Set
    p    : ∀ n → P n

-- A parameterless module application: upstream gives the copies display
-- forms (`M.P n` prints as `P n`).
open module N = M
