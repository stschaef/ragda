{-# OPTIONS --cubical-compatible -WnoUnsupportedIndexedMatch #-}
module IndexedImportedOff where

-- The twin of IndexedImported with the warning switched off: nothing is
-- printed (and nothing is fetched to print it with).
import WTPeano as P

data Vec (A : Set) : P.ℕ → Set where
  []  : Vec A P.ze
  _∷_ : ∀ {n} → A → Vec A n → Vec A (P.su n)

tail : ∀ {A n} → Vec A (P.su n) → Vec A n
tail (x ∷ xs) = xs

import WTPeano as Q

head : ∀ {A n} → Vec A (Q.su n) → A
head (x ∷ xs) = x
