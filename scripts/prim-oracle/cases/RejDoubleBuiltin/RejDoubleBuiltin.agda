module RejDoubleBuiltin where

-- `Agda.Primitive` carries `{-# BUILTIN LEVEL Level #-}`, and the implicit
-- import puts that binding in this file's cone whether or not the file
-- mentions it.  Binding LEVEL a second time must be an error: a port that
-- brought `Agda.Primitive` into scope without also bringing its builtins
-- along would accept this.
open import Agda.Primitive

postulate MyLevel : Set

{-# BUILTIN LEVEL MyLevel #-}
