-- chooseFlex prefers solving a FORCED variable (Rules/LHS/Problem.hs:166),
-- Succeed/Issue1075's coverage shape.  Splitting `All Val (t ∷ ts)` with
-- `_∷_ {x} {xs}` gives `x =?= t`: `x` is forced, so `x := t` and the user's
-- `t` stays a pattern variable, which the third clause can then refine to
-- `A ⇒ B`.  Solving `t := x` instead makes `t` a dot pattern and the third
-- clause's constructor pattern no longer matches its case.
module AccForcedChooseFlex where

data Ty : Set where
  base : Ty
  _⇒_  : Ty → Ty → Ty

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

data Val : Ty → Set where
  vb : Val base
  vf : {A B : Ty} → Val B → Val (A ⇒ B)

data All (P : Ty → Set) : List Ty → Set where
  []  : All P []
  _∷_ : {x : Ty} {xs : List Ty} → P x → All P xs → All P (x ∷ xs)

f : (ts : List Ty) → All Val ts → Ty
f [] [] = base
f (t ∷ ts) (vb ∷ vs) = base
f ((A ⇒ B) ∷ ts) (vf v ∷ vs) = A
