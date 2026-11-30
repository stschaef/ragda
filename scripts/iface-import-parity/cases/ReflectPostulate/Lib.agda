-- The accepting twin of SafeReflectPostulate: without `--safe` the reflected
-- postulate is an ordinary axiom, and its image must load.
module Lib where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.List

unquoteDecl p =
  declarePostulate (arg (arg-info visible (modality relevant quantity-ω)) p)
                   (def (quote Nat) [])
