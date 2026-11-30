open import Agda.Builtin.Bool
module RejOpenInstanceLoopLib.C where
record C (x : Bool) : Set where
  field c : Bool
open C public
