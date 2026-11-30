-- atan2 at Double is RealFloat's class default (atan (y/x)), not C's atan2,
-- which gives ...366e-7 here.  Accepted by f64::atan2.
module RejATan2C where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.String

r : primShowFloat (primFloatATan2 0.5 1234567.0) ≡ "4.0500029565019366e-7"
r = refl
