module AccInstanceGoalHiddenPi where

data ℕ : Set where
  zero : ℕ

postulate P : ℕ → Set

it : {A : Set} ⦃ x : A ⦄ → A
it ⦃ x ⦄ = x

h : ⦃ q : {n : ℕ} → P n ⦄ → {n : ℕ} → P n
h = it

k : ⦃ q : P zero ⦄ → P zero
k = it
