module Base where

data _＝_ {X : Set} : X → X → Set where
  refl : {x : X} → x ＝ x

record Σ {X : Set} (Y : X → Set) : Set where
  constructor _,_
  field
    pr₁ : X
    pr₂ : Y pr₁
open Σ public

data Bool : Set where
  tt ff : Bool

transport : {X : Set} (A : X → Set) {x y : X} → x ＝ y → A x → A y
transport A refl a = a

-- UF.Base's to-Σ-＝, uncurried: the split on p eta-expands σ and τ, and the
-- split on q comes after it (issue 1872's lazy splits).
k2 : {X : Set} {A : X → Set} {σ τ : Σ A}
   → (p : pr₁ σ ＝ pr₁ τ) → transport A p (pr₂ σ) ＝ pr₂ τ → σ ＝ τ
k2 refl refl = refl

-- Two clauses after an eta-expanding split.
h : {σ τ : Σ (λ (_ : Bool) → Bool)} → pr₁ σ ＝ pr₁ τ → Bool → Bool
h refl tt = ff
h refl ff = tt
