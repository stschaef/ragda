{-# OPTIONS --guarded #-}
-- The time-respecting check on meta solutions (MetaVars.hs:1123-1135):
-- `F α x =?= P x` arises in a context where x is bound *before* the lock
-- variable α, but F's telescope binds α first.  The inversion maps x to a
-- variable later than F's lock, so agda refuses to solve F this way and
-- reports an unsolved meta.  Without the check, F := λ α x → P x and this is
-- accepted.
module RejMetaNotTimeRespecting where

primitive
  primLockUniv : Set₁

postulate
  Tick : primLockUniv
  A    : Set
  P    : A → Set
  p    : (x : A) → P x

k : {F : (@tick α : Tick) → A → Set} → ((x : A) (@tick α : Tick) → F α x) → Set
k _ = A

test : Set
test = k (λ x α → p x)
