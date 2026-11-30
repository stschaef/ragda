module RejInstanceGoalVisiblePi where
-- tag: InvalidInstanceHeadType

data ℕ : Set where
  zero : ℕ

postulate P : ℕ → Set

it : {A : Set} ⦃ x : A ⦄ → A
it ⦃ x ⦄ = x

h : (q : (n : ℕ) → P n) → (n : ℕ) → P n
h q = it
