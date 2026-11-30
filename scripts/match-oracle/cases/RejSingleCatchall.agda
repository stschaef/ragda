module RejSingleCatchall where

-- A WRONG ACCEPT before expandCatchalls forced expansion on a single-branch
-- split (`single -> doExpand =<< cs`, CompiledClause/Compile.hs).  The
-- coverage split tree has one branch at position 0 (`mk`), and the
-- catch-all `f d true` sat only in the catch-all branch, *behind* the
-- constructor branch, so the later, overlapping `f (mk _) _` won and
-- `f (mk true) true` computed to `false`.  First match wins: it is `true`.

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data D : Set where
  mk : Bool → D

f : D → Bool → Bool
f (mk true) false = true
f d true = true
f (mk _) _ = false

bad : f (mk true) true ≡ false
bad = refl
