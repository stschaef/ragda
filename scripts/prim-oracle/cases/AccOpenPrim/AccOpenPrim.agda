module AccOpenPrim where

-- A bare `open` of the module `importPrimitives` implicitly imported.
-- Nothing binds `Agda.Primitive` here except that implicit import, so this
-- file is exactly the `bindQModule` the port was missing.
open Agda.Primitive
