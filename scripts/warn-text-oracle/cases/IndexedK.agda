{-# OPTIONS --cubical-compatible --with-K #-}
module IndexedK where

-- Illegal (Deletion): "the K rule, which is incompatible with Cubical Agda".
open import Agda.Builtin.Equality

uip : ∀ {a} {A : Set a} {x y : A} (p q : x ≡ y) → p ≡ q
uip refl refl = refl
