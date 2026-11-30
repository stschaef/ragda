module RejInstancesNoCandidate where

open import Smoke.Base
open import Smoke.Instances

-- Maybe is a semigroup here but not a monoid.
none : Maybe ℕ
none = mempty
