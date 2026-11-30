-- Helper (not a row): a record whose field an importer renames.
module Setoid where

record S : Set₁ where
  field
    Carrier : Set
    _≈_     : Carrier → Carrier → Set
open S public
