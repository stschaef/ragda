{-# OPTIONS --cubical #-}
-- Shared fixture for the transport rows of scripts/ixhit-oracle.sh: the
-- circle, `ua` with the negation equivalence on Bool, the family `Flip`
-- over the circle (`not` round the loop), and two indexed higher inductive
-- types with a path constructor: `W` (no fields) and `V` (a parameter and a
-- field of it).
module IxHITTransp where
open import Agda.Primitive public
open import Agda.Primitive.Cubical public
  renaming (primTransp to transp; primHComp to hcomp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path public
open import Agda.Builtin.Cubical.Glue public
open import Agda.Builtin.Sigma public
open import Agda.Builtin.Bool public

data S¹ : Set where
  base : S¹
  loop : base ≡ base

refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x

not : Bool → Bool
not true = false
not false = true

idEquiv : (X : Set) → X ≃ X
idEquiv X = (λ x → x) , idIsEquiv
  where
  idIsEquiv : isEquiv (λ (x : X) → x)
  equiv-proof idIsEquiv y = (y , refl) , λ z i → snd z (~ i) , λ j → snd z (~ i ∨ j)

postulate
  notIsEquiv : isEquiv not

notEquiv : Bool ≃ Bool
notEquiv = not , notIsEquiv

Glue' : (Y : Set) {φ : I} → Partial φ (Σ Set (λ T → T ≃ Y)) → Set
Glue' Y Te = primGlue Y (λ o → fst (Te o)) (λ o → snd (Te o))

ua : {X Y : Set} → X ≃ Y → X ≡ Y
ua {X} {Y} e i = Glue' Y (λ { (i = i0) → (X , e) ; (i = i1) → (Y , idEquiv Y) })

Flip : S¹ → Set
Flip base = Bool
Flip (loop i) = ua notEquiv i

-- The parity of a loop's winding number.
flips : base ≡ base → Bool
flips p = transp (λ i → Flip (p i)) i0 false

data W : Bool → Set where
  a  : W true
  b  : W false
  sq : a ≡ a

toS : ∀ {x} → W x → S¹
toS a = base
toS b = base
toS (sq i) = loop i

-- A path in the index type that is not `refl` on the nose.
tt' : true ≡ true
tt' i = hcomp (λ k → λ { (i = i0) → true ; (i = i1) → true }) true

data V (A : Set) : Bool → Set where
  pt : A → V A true
  lp : (x : A) → pt x ≡ pt x

field' : ∀ {A x} → V A x → A
field' (pt x) = x
field' (lp x i) = x

vS : ∀ {A x} → V A x → S¹
vS (pt x) = base
vS (lp x i) = loop i

-- A family indexed by the circle, and a function out of it into `Flip`:
-- the index line of a transported element is read back by the function's
-- transpX clause.
data U : S¹ → Set where
  u  : U base
  ul : u ≡ u

gU : ∀ {x} → U x → Flip x
gU u = false
gU (ul i) = false
