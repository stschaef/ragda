-- `TerminationIssue` is recorded and checking goes on (Rules/Decl.hs:468).
-- The module must not certify: no image of it may be written, and an importer
-- that uses the loop as a proof must be rejected warm exactly as cold.
module Lib where

data ⊥ : Set where

data Unit : Set where
  tt : Unit

bad : Unit → ⊥
bad x = bad x
