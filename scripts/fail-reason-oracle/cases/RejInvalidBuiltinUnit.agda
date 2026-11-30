-- tag: InvalidBuiltin
-- BUILTIN UNIT must be a record type with no fields.
module RejInvalidBuiltinUnit where

data Unit : Set where
  unit : Unit

{-# BUILTIN UNIT Unit #-}
