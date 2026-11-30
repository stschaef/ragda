-- Helper for AccApplyImportedPlainModule (not a row).
module FrNest where

data Bool : Set where
  true false : Bool

module Plain where
  val : Bool
  val = true

module Inner (b : Bool) where
  val : Bool
  val = b
