{-# OPTIONS --cubical #-}
-- A transport at the inductive equality of a value that is itself one.
-- `transp` at `_≡_` of a `transpX-_≡_` value reduces through trD's trX
-- clause to `hcomp {i0} _ (transpX-_≡_ (composite) i0 refl)`, so this runs
-- the indexed family's hcomp clause (createMissingHCompClause) and then
-- trX-con: the fibre is flipped twice.  (It does not reach trX-trX: no
-- closed term does; see AccTrXTrXOpen.)
module AccTranspTwiceFlip where
open import TrXBase

transport : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → C x → C y
transport C refl b = b

twice : base ≡ base
twice = transp (λ i → base ≡ loop i) i0 (pathToEq loop)

test : transport Flip twice true ≡ true
test = refl
