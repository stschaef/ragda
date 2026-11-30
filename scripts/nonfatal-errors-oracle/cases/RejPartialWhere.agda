module RejPartialWhere where
open import Agda.Builtin.Bool
-- The local function's warning is recorded and the outer clause is checked.
f : Bool → Bool
f x = go x
  where
  go : Bool → Bool
  go true = false
