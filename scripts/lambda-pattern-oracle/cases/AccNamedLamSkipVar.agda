-- `RejNamedLamSkipVar`'s accept twin: the body's outer variable `u` has the
-- right type, and resolving it one slot off (to the skipped `x : Q`) made
-- ragda reject (cubical `Categories.Displayed.Instances.Element`'s
-- `λ {f = f} … → … α …`).
module AccNamedLamSkipVar where

postulate
  A Q : Set
  P : A → Set

k : (a : A) → ({x : Q} {y : Q} → P a) → Set
k _ _ = Q

g : (a : A) → P a → Set
g a u = k a (λ {y = y} → u)
