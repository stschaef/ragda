-- `12 : Small` needs an instance of `IsTrue (12 < 10)` = ⊥: none exists.
-- A port that dropped the Constraint argument (or kept the literal raw and
-- coerced it) would accept.
module RejConstraintFails where
open import LitOv.Number

twelve : Small
twelve = 12
