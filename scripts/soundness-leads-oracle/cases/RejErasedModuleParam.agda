module RejErasedModuleParam where
open import Agda.Builtin.Bool
module M (@0 b : Bool) where
  x : Bool
  x = true
