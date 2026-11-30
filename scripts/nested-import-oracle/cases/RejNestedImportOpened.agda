-- An `open import` inside a nested module opens privately: x is not in scope
-- after N closes, not even through `open N` ([NotInScope]).
module RejNestedImportOpened where

open import NestedImport.Ty

module N where
  open import NestedImport.Lib using (x)

  y : D
  y = x

open N

z : D
z = x
