-- tag: ImpossibleConstructor.UnifyConflict
module RejImpossibleConstructorConflict where

data Bool : Set where
  true false : Bool

data _≡_ (x : Bool) : Bool → Set where
  refl : x ≡ x

-- refl at `true ≡ false`: the unifier's Conflict, a hard
-- ImpossibleConstructor (Rules/LHS.hs:1511).
f : true ≡ false → Bool
f refl = true
