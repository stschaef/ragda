module RejErasedWord where
open import Agda.Builtin.Bool
f : @erased Bool → Bool
f _ = true
