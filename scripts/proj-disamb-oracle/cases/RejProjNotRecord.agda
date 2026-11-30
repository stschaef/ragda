-- The principal argument is not of a record type at all:
-- `refuseProjNotRecordType`.
module RejProjNotRecord where

data Bool : Set where
  true false : Bool

record R : Set where
  field f : Bool
open R

record S : Set where
  field f : Bool
open S

bad : Bool → Bool
bad b = f b
