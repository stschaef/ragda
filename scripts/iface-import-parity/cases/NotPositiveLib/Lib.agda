-- `NotStrictlyPositive` is recorded and checking goes on (Positivity.hs:187).
-- The module must not certify: no image of it may be written, and an importer
-- that builds the paradox on top must be rejected warm exactly as cold.
module Lib where

data ⊥ : Set where

data Bad : Set where
  c : (Bad → ⊥) → Bad
