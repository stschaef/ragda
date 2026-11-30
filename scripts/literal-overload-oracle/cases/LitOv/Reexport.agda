-- Imports LitOv.Number privately: its FROMNAT binding is still visible to
-- any module that imports this one (builtins are not scoped), but the name
-- fromNat is not re-exported.
module LitOv.Reexport where
open import LitOv.Number using (Small; mk)

data Unit : Set where
  unit : Unit
