-- The principal argument's type is a meta that nothing ever solves, so the
-- postponed projection application never resumes and `agda` 2.9.0 rejects
-- (unsolved constraints).  **Must-fail row**: a port that picked the first
-- candidate when the type said nothing would accept this with `h : R → Bool`.
module RejProjBlockedForever where

data Bool : Set where
  true false : Bool

record R : Set where
  field f : Bool
open R

record S : Set where
  field f : Bool
open S

h = λ x → f x
