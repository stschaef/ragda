{-# OPTIONS --instance-search-depth=5 #-}
module RejInstanceDepth5 where
-- tag: InstanceSearchDepthExhausted

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data P : Nat → Set where
  instance
    pz : P zero
    ps : ∀ {n} ⦃ _ : P n ⦄ → P (suc n)

it : {A : Set} ⦃ x : A ⦄ → A
it ⦃ x ⦄ = x

t : P (suc (suc (suc (suc (suc zero)))))
t = it
