-- The FROMNAT binding reaches this module only transitively (LitOv.Public
-- imports LitOv.Number), and fromNat is in scope through Public's
-- re-export.  `7 : Small` must be `mk 7`; a port that only saw directly
-- imported builtins keeps 7 raw and rejects (Nat ≠ Small).
module AccTransitiveBinding where
open import Agda.Builtin.Equality
open import LitOv.Public

seven : Small
seven = 7

thm : seven ≡ mk 7
thm = refl
