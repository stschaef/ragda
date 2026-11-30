{-# OPTIONS --cubical #-}
-- Shared fixture for scripts/trx-oracle.sh: the circle, `pathToEq` (a
-- transport at the inductive equality, which reduces to `transpX-_≡_`),
-- `ua` with an equivalence whose proof is the library's copattern one, and
-- the negation equivalence on Bool.
module TrXBase where
open import Agda.Primitive public
open import Agda.Primitive.Cubical public
  renaming (primTransp to transp; primHComp to hcomp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path public renaming (_≡_ to _≡P_)
open import Agda.Builtin.Cubical.Glue public
open import Agda.Builtin.Sigma public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Bool public
open import Agda.Builtin.Nat public

data S¹ : Set where
  base : S¹
  loop : base ≡P base

reflP : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡P x
reflP {x = x} = λ _ → x

pathToEq : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡P y → x ≡ y
pathToEq {x = x} p = transp (λ i → x ≡ p i) i0 refl

not : Bool → Bool
not true = false
not false = true

notnot : (b : Bool) → not (not b) ≡P b
notnot true = reflP
notnot false = reflP

idEquiv : (X : Set) → X ≃ X
idEquiv X = (λ x → x) , idIsEquiv
  where
  idIsEquiv : isEquiv (λ (x : X) → x)
  equiv-proof idIsEquiv y = (y , reflP) , λ z i → snd z (~ i) , λ j → snd z (~ i ∨ j)

postulate
  notIsEquiv : isEquiv not

notEquiv : Bool ≃ Bool
notEquiv = not , notIsEquiv

Glue' : (Y : Set) {φ : I} → Partial φ (Σ Set (λ T → T ≃ Y)) → Set
Glue' Y Te = primGlue Y (λ o → fst (Te o)) (λ o → snd (Te o))

ua : {X Y : Set} → X ≃ Y → X ≡P Y
ua {X} {Y} e i = Glue' Y (λ { (i = i0) → (X , e) ; (i = i1) → (Y , idEquiv Y) })

-- A family over the circle that is not constant: the fibre is Bool, and
-- going round the loop is `not`.
Flip : S¹ → Set
Flip base = Bool
Flip (loop i) = ua notEquiv i
