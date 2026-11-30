module AccOverlapLevelOnly where
open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality
record C {ℓ} (A : Set ℓ) : Set where
  field val : Nat
open C
instance
  cdef : ∀ {ℓ} {A : Set ℓ} → C A
  cdef = record { val = 0 }
  {-# OVERLAPPABLE cdef #-}
  clist : ∀ {ℓ} {A : Set ℓ} → C (List A)
  clist = record { val = 1 }
g : ∀ {a b} {A : Set a} {B : Set b} {{c : C (List (A → B))}} → A → B → Nat
g {{c}} _ _ = val c
test : g zero zero ≡ 1
test = refl
