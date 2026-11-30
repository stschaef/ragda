-- The floor, beside a solved sort meta: a call that **grows**.
--
-- No mask, no meta and no SCC partition can make `grow n = grow (suc n)`
-- terminate.  `RejSelfLoopCubical` and `RejGrowCubical` play this role for
-- `--cubical`; this row plays it for the sort-meta path, and it is what says
-- the refusal on that path was *narrowed* rather than switched off.  A port
-- that had stopped running the termination checker on any file containing a
-- sort meta would pass `AccNonRecSortMeta` and fail here.
module RejGrowSortMeta where

data ⊥ : Set where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

postulate
  F     : Set → Set
  _<$>_ : {A B : Set} → (A → B) → F A → F B
  _<*>_ : {A B : Set} → F (A → B) → F A → F B

const : {A B : Set} → A → B → A
const a b = a

-- The solved sort meta.
test : {A B : Set} → F A → F B → F A
test x y = (const <$> x) <*> y

grow : Nat → ⊥
grow n = grow (suc n)

absurd : ⊥
absurd = grow zero
