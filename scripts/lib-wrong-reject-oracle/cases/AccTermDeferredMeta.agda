-- TypeTopology (MGS/UF style), reduced.  The module telescope leaves the
-- pair's family meta open (`y' : Y x` against `_Y x`, non-linear); p's body
-- (ap₁'s implicit argument) mentions it, and q solves it.  p's termination
-- check met the open meta and refused; it is now checked again when the
-- enclosing declaration ends (rules::decl::check_termination_).
module AccTermDeferredMeta where

open import Agda.Primitive renaming (Set to Type)

record Σ {u v} {X : Type u} (Y : X → Type v) : Type (u ⊔ v) where
  constructor _,_
  field
   pr₁ : X
   pr₂ : Y pr₁
open Σ public

data _＝_ {u} {X : Type u} : X → X → Type u where
  refl : {x : X} → x ＝ x

postulate
  F : ∀ {u v} {X : Type u} (Y : X → Type v) {a b : X} → a ＝ b → Type v
  ap₁ : ∀ {u v} {X : Type u} {Y : X → Type v} {a b : Σ Y} → a ＝ b → pr₁ a ＝ pr₁ b
  G : ∀ {u v} {X : Type u} {Y : X → Type v} {a b : Σ Y} (r : a ＝ b) → F Y (ap₁ r)

module _ {u v} {X : Type u} {Y : X → Type v} {x : X} {y : Y x} (y' : Y x) (r : (x , y) ＝ (x , y')) where
  p : x ＝ x
  p = ap₁ r

  q : F Y p
  q = G r
