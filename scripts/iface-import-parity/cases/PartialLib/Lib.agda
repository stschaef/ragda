-- `CoverageIssue` is recorded and checking goes on (Coverage.hs:207-212).
-- The module must not certify: no image of it may be written, and an importer
-- that needs the missing case to reduce must be rejected warm exactly as cold.
module Lib where

open import Agda.Builtin.Bool

f : Bool → Bool
f true = true
