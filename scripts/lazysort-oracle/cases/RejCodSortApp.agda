-- `P lzero : Set₁` is not a `Set`.
module RejCodSortApp where

open import Agda.Primitive

P : (l : Level) → Set (lsuc l)
P l = (A : Set l) → A → A

bad : Set
bad = P lzero
