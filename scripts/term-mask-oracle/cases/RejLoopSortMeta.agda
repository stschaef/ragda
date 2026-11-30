-- The must-fail for `AccNonRecSortMeta`: the *same* solved sort meta, in a
-- file that also contains a call that never decreases.
--
-- `loop` is `loop n = loop n`.  It terminates for nobody, and the only way it
-- can be accepted is for its call to be missing from the graph.  The point of
-- the row is that the solved sort meta beside it must not be what rescues the
-- file: before `RecCheck`'s `MetaS` arm followed the instantiation the whole
-- file stopped at exit 86, which counts as a rejection and would have hidden
-- a wrong accept here.  Now the refusal has to come from the termination
-- checker having *looked*.
--
-- `⊥` and `absurd` are what makes it a soundness row rather than a style one:
-- if `loop` is accepted, `absurd` is a closed inhabitant of the empty type.
module RejLoopSortMeta where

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

loop : Nat → ⊥
loop n = loop n

absurd : ⊥
absurd = loop zero
