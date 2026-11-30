data ℕ : Set where
  ze : ℕ
  su : ℕ → ℕ

f : (ℕ → ℕ) → ℕ → ℕ
f g n = g n

syntax f g n = n , g

-- A `?` at the start of a one-character hole is a new point, not the
-- hole being given (give_gen removes it first, issue 3000).
h : ℕ
h = ?

k : ℕ
k = ?

l : ℕ
l = ?
