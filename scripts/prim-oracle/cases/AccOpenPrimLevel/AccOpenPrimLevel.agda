module AccOpenPrimLevel where

-- `Level` is *not* in the implicit using-list; opening the module is what
-- brings it in.
open Agda.Primitive

postulate F : (a : Level) → Set a → Set a
