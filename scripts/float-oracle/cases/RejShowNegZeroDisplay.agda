-- show (-0.0) is "-0.0".  Accepted by format!("{}"), which prints "-0".
module RejShowNegZeroDisplay where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.String

r : primShowFloat -0.0 ≡ "-0"
r = refl
