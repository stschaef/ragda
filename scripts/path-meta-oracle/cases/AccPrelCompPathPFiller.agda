{-# OPTIONS --cubical #-}
-- Cubical.Foundations.Prelude's compPathP-filler, standalone: the census
-- blocker.  `compPathP p q`'s implicit `B` is solved from `q`'s path
-- applications (`_B Γ @ i = B @ i`), and `B_i1` from the boundary.
module AccPrelCompPathPFiller where
open import Agda.Primitive using (Level; SSet) renaming (Set to Type)
open import Agda.Builtin.Cubical.Path
import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)
open import Agda.Primitive.Cubical
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_;
            primComp to comp; primHComp to hcomp; itIsOne to 1=1)

_[_↦_] : ∀ {ℓ} (A : Type ℓ) (φ : I) (u : Partial φ A) → SSet ℓ
A [ φ ↦ u ] = Sub A φ u

infix 4 _[_↦_]

private
  variable
    ℓ : Level
    A : Type ℓ
    x y z w : A

hfill : {A : Type ℓ} {φ : I} (u : ∀ i → Partial φ A) (u0 : A [ φ ↦ u i0 ]) (i : I) → A
hfill {φ = φ} u u0 i =
  hcomp (λ j → λ { (φ = i1) → u (i ∧ j) 1=1 ; (i = i0) → outS u0 }) (outS u0)

fill : {ℓ' : I → Level} (A : ∀ i → Type (ℓ' i)) {φ : I}
       (u : ∀ i → Partial φ (A i)) (u0 : A i0 [ φ ↦ u i0 ]) (i : I) → A i
fill A {φ = φ} u u0 i =
  comp (λ j → A (i ∧ j)) (λ j → λ { (φ = i1) → u (i ∧ j) 1=1 ; (i = i0) → outS u0 }) (outS u0)

refl : x ≡ x
refl {x = x} _ = x

doubleComp-faces : {x y z w : A} (p : x ≡ y) (r : z ≡ w) (i : I) (j : I) → Partial (i ∨ ~ i) A
doubleComp-faces p r i j (i = i0) = p (~ j)
doubleComp-faces p r i j (i = i1) = r j

_∙∙_∙∙_ : x ≡ y → y ≡ z → z ≡ w → x ≡ w
(p ∙∙ q ∙∙ r) i = hcomp (doubleComp-faces p r i) (q i)

doubleCompPath-filler : (p : x ≡ y) (q : y ≡ z) (r : z ≡ w)
                      → PathP (λ j → p (~ j) ≡ r j) q (p ∙∙ q ∙∙ r)
doubleCompPath-filler p q r j i = hfill (doubleComp-faces p r i) (inS (q i)) j

_∙_ : x ≡ y → y ≡ z → x ≡ z
p ∙ q = refl ∙∙ p ∙∙ q

compPath-filler : (p : x ≡ y) (q : y ≡ z) → PathP (λ j → x ≡ q j) p (p ∙ q)
compPath-filler p q = doubleCompPath-filler refl p q

compPathP : {A : I → Type ℓ} {x : A i0} {y : A i1} {B_i1 : Type ℓ} {B : (A i1) ≡ B_i1} {z : B i1}
            → PathP A x y → PathP (λ i → B i) y z → PathP (λ j → ((λ i → A i) ∙ B) j) x z
compPathP {A = A} {x = x} {B = B} p q i =
  comp (λ j → compPath-filler (λ i → A i) B j i)
       (λ j → λ { (i = i0) → x ; (i = i1) → q j })
       (p i)

compPathP-filler : {A : I → Type ℓ} {x : A i0} {y : A i1} {B_i1 : Type ℓ} {B : A i1 ≡ B_i1} {z : B i1}
  (p : PathP A x y) (q : PathP (λ i → B i) y z)
  → PathP (λ j → PathP (λ k → (compPath-filler (λ i → A i) B j k)) x (q j)) p (compPathP p q)
compPathP-filler {A = A} {x = x} {B = B} p q j i =
  fill (λ j → compPath-filler (λ i → A i) B j i)
       (λ j → λ { (i = i0) → x ; (i = i1) → q j })
       (inS (p i)) j
