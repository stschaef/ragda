module WarmPlain where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module M where
  postulate
    comm : ∀ n m → n + m ≡ m + n
    P    : Nat → Set
    p    : ∀ n → P n
