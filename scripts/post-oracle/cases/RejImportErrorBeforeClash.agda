{-# OPTIONS --safe #-}
-- The import is checked before its options are compared: its own type
-- error comes first, not CoInfectiveImport.
module RejImportErrorBeforeClash where

open import PostLowBad
