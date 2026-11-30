module RejDottedConstructorSplit where
-- tag: ForcedConstructorNotInstantiated
-- `.c x` is a lazy constructor pattern (applyAPattern); nothing forces it,
-- so the split on it fails.  ragda used to drop `x` and check `.c` as a dot
-- pattern.

data D : Set where
  c : D -> D

f : D -> Set
f (.c x) = D
