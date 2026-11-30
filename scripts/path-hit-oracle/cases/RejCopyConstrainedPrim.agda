{-# OPTIONS --cubical #-}
module RejCopyConstrainedPrim where

import Agda.Primitive.Cubical as C

-- A copy of primPOr would escape cubicalPrimitiveArgsCheck.
module M = C
