module UselessPublicNone where

-- The twin: `public` on an `open` inside the module body raises nothing.
open import Agda.Builtin.Nat public
import Agda.Builtin.Bool as B
open B public
