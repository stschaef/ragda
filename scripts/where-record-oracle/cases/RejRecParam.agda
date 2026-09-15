-- `AccRecParam`'s `s1` with the field value changed from `unit` to `true`.
-- The parameter is `Unit`, so a `Bool` must not fit.
--
-- A checker that did not instantiate the field telescope with the record's
-- parameters would compare `true` against the uninstantiated `X` -- a variable
-- -- and could accept.
module RejRecParam where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

record S (X : Set) : Set where
  field un : X

s1 : S Unit
s1 = record { un = true }
