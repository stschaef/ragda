module AccCatchallBacktrack where

postulate K : Set

data SUList : K → Set where
  cons : ∀ {k} (es : SUList k) → SUList k

data Tri : Set where
  tri< tri> : Tri

postulate
  k : K
  compareK : Tri

diff : SUList k → SUList k → Tri → Set
diff (cons _) _     tri< = K
diff es₁ (cons es₂) tri> = diff es₁ es₂ compareK

right : (e : SUList k) → diff (cons e) (cons e) tri> → diff (cons e) e compareK
right e x = x
