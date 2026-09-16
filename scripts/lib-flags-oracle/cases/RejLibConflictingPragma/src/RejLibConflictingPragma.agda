{-# OPTIONS --type-in-type #-}
module RejLibConflictingPragma where

data Unit : Set where
  unit : Unit

id : Unit -> Unit
id x = x
