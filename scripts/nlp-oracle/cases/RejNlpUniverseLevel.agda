{-# OPTIONS --no-load-primitives #-}
-- Type : Type must still be a universe inconsistency.
module RejNlpUniverseLevel where

{-# BUILTIN TYPE Type #-}

bad : Type
bad = Type
