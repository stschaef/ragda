{-# OPTIONS --cubical #-}
-- Shared fixture for scripts/hcomp-sides-oracle.sh: the circle, `ua` with the
-- negation equivalence on Bool, the family `Flip` over the circle that is
-- `not` round the loop, and cubical's `wedgeMapS¹`
-- (Cubical.ZCohomology.GroupStructure), whose `loop i` case splits on the
-- second argument: the coverage checker writes its `hcomp` clause under the
-- interval variable `i`.
module HSBase where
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

-- Going round the loop is `not`.
Flip : S¹ → Set
Flip base = Bool
Flip (loop i) = ua notEquiv i

-- How often a loop flips: the parity of its winding number.
flips : base ≡ base → Bool
flips p = transp (λ i → Flip (p i)) i0 false

wm : S¹ → S¹ → S¹
wm base y = y
wm (loop i) base = loop i
wm (loop i) (loop j) =
  hcomp (λ k → λ { (i = i0) → loop j
                  ; (i = i1) → loop (j ∧ k)
                  ; (j = i0) → loop i
                  ; (j = i1) → loop (i ∧ k)})
        (loop (i ∨ j))

-- `refl ∙ loop` as cubical writes it: an hcomp whose i1 side is the loop.
reflLoop : base ≡ base
reflLoop i = hcomp (λ k → λ { (i = i0) → base ; (i = i1) → loop k }) base

-- A constant hcomp at base.
hbase : base ≡ base
hbase i = hcomp (λ k → λ { (i = i0) → base ; (i = i1) → base }) base
