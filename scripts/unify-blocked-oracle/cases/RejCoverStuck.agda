module RejCoverStuck where

postulate
  I   : Set
  i j : I

data D : I → I → Set where
  d : D i i
  e : D j j

-- Coverage must decide whether `e` is a case: `j ≟ i` is stuck, so the
-- split fails with SplitError.UnificationStuck (Coverage.hs:356-362).
f : ∀ {x} → D i x → Set₁
f d = Set
