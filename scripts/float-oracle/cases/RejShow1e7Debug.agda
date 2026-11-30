-- show 1.0e7 is "1.0e7".  Accepted by format!("{:?}"), which prints
-- "10000000.0".
module RejShow1e7Debug where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.String

r : primShowFloat 1.0e7 ≡ "10000000.0"
r = refl
