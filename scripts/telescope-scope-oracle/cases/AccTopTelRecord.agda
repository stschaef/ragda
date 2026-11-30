module AccTopTelRecord where

open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
open import TopTelRecBase
import TopTelRec

module I = TopTelRec Bool (pack true true) refl

chk : I.q ≡ true
chk = refl
