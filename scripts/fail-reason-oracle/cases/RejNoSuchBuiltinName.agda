-- tag: NoSuchBuiltinName
-- A GenericError("NoSuchBuiltinName: ...") raise, now printed under its
-- upstream name (agda-cli GENERIC_NAMED).
module RejNoSuchBuiltinName where

postulate X : Set

{-# BUILTIN NOSUCHTHING X #-}
