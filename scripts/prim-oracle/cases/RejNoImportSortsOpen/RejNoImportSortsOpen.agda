{-# OPTIONS --no-import-sorts #-}
module RejNoImportSortsOpen where

-- The other conjunct.  `importPrimitives` returns `[]`, so nothing is
-- imported and nothing is bound -- including the module name.
open Agda.Primitive
