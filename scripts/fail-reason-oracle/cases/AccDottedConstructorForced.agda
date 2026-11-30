module AccDottedConstructorForced where
-- The twin of RejDottedConstructorSplit: matching on `Fin n` forces `n`, so
-- the lazy `.s n` is never split on, and `n` is bound by it.

data N : Set where
  z : N
  s : N -> N

data Fin : N -> Set where
  fz : {n : N} -> Fin (s n)
  fs : {n : N} -> Fin n -> Fin (s n)

f : (n : N) -> Fin n -> N
f (.s n) fz = n
f (.s n) (fs i) = n
