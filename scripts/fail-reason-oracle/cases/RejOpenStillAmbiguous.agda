module RejOpenStillAmbiguous where
-- tag: AmbiguousModule
-- Resolving first must not hide a genuine ambiguity.

module X where
  module A where
module Y where
  module A where

open X
open Y
open A
