-- Helper (not a row): renames the field and uses the new spelling, so the
-- respelled occurrence reaches an importer through this module.
module Mid where

open import Setoid renaming (_≈_ to _~_)

rel : (s : S) → Carrier s → Carrier s → Set
rel s = _~_ s
