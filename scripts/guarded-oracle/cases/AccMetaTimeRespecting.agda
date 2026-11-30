{-# OPTIONS --guarded #-}
-- Twin of RejMetaNotTimeRespecting with the binders in time order: x is
-- bound before α both in the context and in F's telescope, so the solution
-- F := λ x α → P x respects time and agda solves it.
module AccMetaTimeRespecting where

primitive
  primLockUniv : Set₁

postulate
  Tick : primLockUniv
  A    : Set
  P    : A → Set
  p    : (x : A) → P x

k : {F : A → (@tick α : Tick) → Set} → ((x : A) (@tick α : Tick) → F x α) → Set
k _ = A

test : Set
test = k (λ x α → p x)
