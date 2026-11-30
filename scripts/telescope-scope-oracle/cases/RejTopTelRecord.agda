module RejTopTelRecord where

-- `e : pt ≡ other` is `true ≡ false` here, so refl must not check.
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
open import TopTelRecBase
import TopTelRec

module I = TopTelRec Bool (pack true false) refl
