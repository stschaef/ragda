{-# OPTIONS --without-K #-}
module AccLhsUsableModBlocked where
-- TypeTopology.SigmaDiscrete, reduced.  f's LHS unifies y with a twin meta
-- made at quantity 0 while checking f's type.  usableMod blocks that step
-- only (Unify.hs:892, UnifyBlocked); a later Deletion step's occurs check
-- promotes the meta.  Was "a constraint was never unblocked".

open import Agda.Primitive renaming (Set to Type)

variable u v : Level

record Σ {X : Type u} (Y : X → Type v) : Type (u ⊔ v) where
  constructor _,_
  field
   pr₁ : X
   pr₂ : Y pr₁
open Σ public
infixr 50 _,_

data _＝_ {X : Type u} : X → X → Type u where
  refl : {x : X} → x ＝ x
infix 0 _＝_

data _+_ (A : Type u) (B : Type v) : Type (u ⊔ v) where
  inl : A → A + B
  inr : B → A + B

data 𝟘 : Type where

dec : Type u → Type u
dec A = A + (A → 𝟘)

iso : {X : Type u} → X → Type u
iso x = ∀ y → dec (x ＝ y)

transport : {X : Type u} (A : X → Type v) {x y : X} → x ＝ y → A x → A y
transport A refl a = a

ap : {X : Type u} {Y : Type v} (f : X → Y) {x x' : X} → x ＝ x' → f x ＝ f x'
ap f refl = refl

from-Σ : {X : Type u} {Y : X → Type v} {a b : Σ Y} (r : a ＝ b)
       → transport Y (ap pr₁ r) (pr₂ a) ＝ pr₂ b
from-Σ refl = refl

postulate
  h-iso : {X : Type u} (x : X) → iso x → ∀ {y} (p q : x ＝ y) → p ＝ q

Σ-iso : {X : Type u} {Y : X → Type v} {x : X} {y : Y x}
      → iso x → iso y → iso (x , y)
Σ-iso {u} {v} {X} {Y} {x} {y} d e (x' , y') = g (d x')
 where
  g : dec (x ＝ x') → dec ((x , y) ＝ (x' , y'))
  g (inl refl) = f (e y')
   where
    f : dec (y ＝ y') → dec (_＝_ {X = Σ Y} (x , y) (x' , y'))
    f (inl refl) = inl refl
    f (inr ψ)    = inr c
     where
      c : x , y ＝ x' , y' → 𝟘
      c r = ψ t
       where
        p : x ＝ x'
        p = ap pr₁ r

        q : transport Y p y ＝ y'
        q = from-Σ r

        s : p ＝ refl
        s = h-iso x d p refl

        t : y ＝ y'
        t = transport (λ - → transport Y - y ＝ y') s q

  g (inr φ) = inr (λ q → φ (ap pr₁ q))
