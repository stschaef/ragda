-- A *used* argument of a definition outside the block is normalised before
-- occurrence analysis: `Sel true D D` is `D`, although `Sel`'s own
-- `defArgOccurrences` mark its third argument negative.  Leaving it
-- unnormalised (as an `Unused` argument is) would reject this.
module AccUsedArgNormalised where

data ⊥ : Set where

data Bool : Set where
  true false : Bool

Sel : Bool → Set → Set → Set
Sel true  A B = A
Sel false A B = B → ⊥

data Wrap (A : Set) : Set where
  w : A → Wrap A

data D : Set where
  c : Wrap (Sel true D D) → D
