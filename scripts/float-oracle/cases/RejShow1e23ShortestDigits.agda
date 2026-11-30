-- show 1e23 is "9.999999999999999e22": GHC's floatToDigits has exclusive
-- rounding boundaries.  Accepted by GHC's formatting over Rust's shortest
-- digits ({:e}), which is what pretty.rs's show_double used to be.
module RejShow1e23ShortestDigits where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.String

r : primShowFloat 1e23 ≡ "1.0e23"
r = refl
