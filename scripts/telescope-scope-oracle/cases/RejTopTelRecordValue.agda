module RejTopTelRecordValue where

-- I.q is the first field, not the second.
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
open import TopTelRecBase
import TopTelRec

postulate e : true ≡ false

module I = TopTelRec Bool (pack true false) e

chk : I.q ≡ false
chk = refl
