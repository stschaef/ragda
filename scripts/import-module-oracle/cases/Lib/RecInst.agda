module Lib.RecInst where

-- test/Succeed/Issue2320, with R₂ made no-eta: inside R₂'s own record module
-- instance search may still use the fields of the record variable
-- (InstanceArguments.hs etaExpand's `isRecordModule` test, which reads the
-- current module).
record R₁ : Set₁ where
  field
    A : Set

open R₁ ⦃ … ⦄

record R₂ : Set₁ where
  no-eta-equality
  field
    ⦃ r₁ ⦄ : R₁

  B : Set
  B = A
