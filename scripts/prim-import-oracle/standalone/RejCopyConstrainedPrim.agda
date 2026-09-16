-- `~/agda/test/Fail/Issue2446`: a module application that would copy
-- `primPOr`, a primitive with typechecking constraints.
-- `[TriedToCopyConstrainedPrim]`; unported, and the second of the three
-- reasons `Agda.Primitive.Cubical` is still refused.
{-# OPTIONS --cubical #-}
module RejCopyConstrainedPrim where

import Agda.Primitive.Cubical as C

module M = C
