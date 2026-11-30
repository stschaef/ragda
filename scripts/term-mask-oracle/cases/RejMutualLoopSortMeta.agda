-- The must-fail for the *SCC* half of the same change.
--
-- `RecCheck` decides which definitions are actually recursive, and a block it
-- calls acyclic is **never analysed at all** -- every member is marked
-- terminating outright.  So the direction of a mistake there is the opposite
-- of everywhere else in `termination/`: too few edges accepts.
--
-- `even` and `odd` are mutually recursive and neither argument decreases.
-- Their block also contains `test`, whose elaboration leaves a solved sort
-- meta, so the walker meets a `MetaS` while collecting the block's names.
-- Following that meta must not cost the `even <-> odd` edges: if it did, the
-- SCC would be acyclic, the size-change analysis would be skipped, and both
-- would be marked terminating with no analysis -- which `absurd` then turns
-- into a closed inhabitant of `⊥`.
module RejMutualLoopSortMeta where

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

mutual

  -- The solved sort meta, inside the mutual block.
  test : {A B : Set} → F A → F B → F A
  test x y = (const <$> x) <*> y

  even : Nat → ⊥
  even n = odd (suc n)

  odd : Nat → ⊥
  odd n = even (suc n)

absurd : ⊥
absurd = even zero
