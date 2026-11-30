-- A partial type-level function (`CoverageIssue` recorded, Coverage.hs:207-212).
-- The importer uses the missing case in a type: `F false` is stuck, so it is
-- not `Unit`, cold and warm alike, and no image of this module is written.
module Lib where

open import Agda.Builtin.Bool

data Unit : Set where
  tt : Unit

F : Bool → Set
F true = Unit
