{-# OPTIONS --cubical-compatible #-}
module IndexedImported where

-- The constructor comes from an imported module and is spelled through the
-- name the import gave it (`P.su`), then through a second import of the same
-- module (`Q.su` is the later spelling; the first one in scope wins).
import WTPeano as P

data Vec (A : Set) : P.ℕ → Set where
  []  : Vec A P.ze
  _∷_ : ∀ {n} → A → Vec A n → Vec A (P.su n)

tail : ∀ {A n} → Vec A (P.su n) → Vec A n
tail (x ∷ xs) = xs

import WTPeano as Q

head : ∀ {A n} → Vec A (Q.su n) → A
head (x ∷ xs) = x
