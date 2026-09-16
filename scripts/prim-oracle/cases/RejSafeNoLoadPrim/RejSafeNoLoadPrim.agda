{-# OPTIONS --safe --no-load-primitives #-}
module RejSafeNoLoadPrim where

-- `test/Fail/Issue6244`: the module's own OPTIONS conflict with getting
-- `Agda.Primitive` at all.  `--no-load-primitives` is in
-- `unsafePragmaOptions`, so `--safe` refuses it.
