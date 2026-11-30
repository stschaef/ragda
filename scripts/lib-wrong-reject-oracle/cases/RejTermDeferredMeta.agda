-- AccTermDeferredMeta, with p looping through itself.  p's body mentions the
-- still-open family meta, so its termination check is deferred; the re-check
-- at the end of the module declaration must still see the call `p n` and
-- reject.  (A deferral that skipped the re-check would accept this.)
module RejTermDeferredMeta where

open import Agda.Primitive renaming (Set to Type)
open import Agda.Builtin.Nat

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

const : ∀ {u v} {A : Type u} {B : Type v} → A → B → A
const a _ = a

module _ {u v} {X : Type u} {Y : X → Type v} {x : X} {y : Y x} (y' : Y x) (r : (x , y) ＝ (x , y')) where
  p : Nat → x ＝ x
  p n = const (ap₁ r) (p n)

  q : F Y (p 0)
  q = G r
