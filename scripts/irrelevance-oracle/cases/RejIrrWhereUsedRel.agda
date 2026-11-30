-- Issue3627's shape, used relevantly: a definition in the where-module of an
-- irrelevant copattern clause is irrelevant, so a relevant use is rejected.
module RejIrrWhereUsedRel where

open import Agda.Builtin.Bool

record Squash {ℓ} (A : Set ℓ) : Set ℓ where
  field
    .unsquash : A
open Squash

f : .Bool → Squash Set₁
f b .unsquash = Set
  module M where
    B : Bool
    B = b

k : Bool
k = M.B true
