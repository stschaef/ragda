{-# OPTIONS --safe #-}
-- `declarePostulate` under `--safe` records the error warning
-- `SafeFlagPostulate` (Unquote.hs:1018) and goes on.  The module must not
-- certify, so no image of it may be written, and an importer must reject
-- warm exactly as it does cold.
module Lib where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.List

unquoteDecl p =
  declarePostulate (arg (arg-info visible (modality relevant quantity-ω)) p)
                   (def (quote Nat) [])
