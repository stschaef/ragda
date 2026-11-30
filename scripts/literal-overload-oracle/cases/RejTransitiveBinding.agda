-- As AccTransitiveBinding, but `12 : Small` is `fromNat 12`, whose
-- Constraint `IsTrue (12 < 10)` has no instance.
module RejTransitiveBinding where
open import LitOv.Public

twelve : Small
twelve = 12
