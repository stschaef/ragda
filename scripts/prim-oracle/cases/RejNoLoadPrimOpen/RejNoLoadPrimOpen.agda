{-# OPTIONS --no-load-primitives #-}
module RejNoLoadPrimOpen where

-- A module that opted out must not see `Agda.Primitive` -- not its names and
-- not its module name.  `optImportSorts = _optImportSorts && optLoadPrimitives`
-- (Base.hs:432) is what makes this a rejection.
open Agda.Primitive
