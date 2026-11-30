module RejBlockedPatternWrongType where

-- The lambda's domain is a meta when it is checked; the expected type later
-- solves it to R, which has no constructor `a`.  Postponing must re-check the
-- pattern, not accept it.

data Q : Set where
  a : Q

data R : Set where
  b : R

postulate
  helper : ∀ {T : Set} → (T → T) → T

test : R
test = helper λ { a → a }
