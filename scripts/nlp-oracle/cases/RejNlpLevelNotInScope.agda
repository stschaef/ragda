{-# OPTIONS --no-load-primitives #-}
-- Agda.Primitive is not loaded, so its Level is not available either,
-- not even qualified.
module RejNlpLevelNotInScope where

{-# BUILTIN TYPE Type #-}

postulate
  A : Agda.Primitive.Level → Type
