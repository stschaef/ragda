-- Re-exports fromNat publicly; the FROMNAT binding itself lives in
-- LitOv.Number, one import further away.
module LitOv.Public where
open import LitOv.Number public using (fromNat; Small; mk; NumberSmall; NumberNat; top)
