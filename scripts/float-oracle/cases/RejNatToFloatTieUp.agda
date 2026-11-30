-- 2^64 + 2^11 is a tie between two doubles; fromInteger rounds to even
-- (down).  Accepted by round-half-up.
module RejNatToFloatTieUp where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality

r : primNatToFloat 18446744073709553664 ≡ 1.8446744073709556e19
r = refl
