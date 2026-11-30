-- **Must-fail row** for `checkParameters` (issue #1976): both `F`s are
-- fields of `M.R` instantiated at `A` and at `C`, and the target is
-- `M.R B`.  Neither candidate's parameters fit, so `agda` 2.9.0 rejects.
-- A port that skipped the parameter check would take the first candidate
-- and accept.
module RejProjPatWrongParams where

postulate
  A B C : Set

module M (_ : Set) where
  record R : Set₂ where
    field
      F : Set₁
  open R public

module MA = M A
module MC = M C
open MA
open MC

test : M.R B
F test = Set
