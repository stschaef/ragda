-- patternBindingForcedVars, observed through termination.  Splitting
-- `Even m` with `es {n} e` solves `m := s (s n)`, `n` forced; the solution
-- becomes the lazy constructor pattern `s (s n)` binding `n`, so the
-- recursive call `f n …` is a structural descent on the first argument.
-- Left a dot pattern, the first argument would carry no order (dot-pattern
-- termination is not ported) and the second does not decrease, so the
-- definition would be rejected.
module AccForcedBindingTermination where

data N : Set where
  z : N
  s : N → N

data Even : N → Set where
  ez : Even z
  es : {n : N} → Even n → Even (s (s n))

postulate same : {n : N} → Even n → Even n

f : (m : N) → Even m → N
f m ez     = z
f m (es {n} e) = f n (same e)
