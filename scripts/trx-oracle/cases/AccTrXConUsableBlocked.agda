{-# OPTIONS --cubical -WnoUnsupportedIndexedMatch #-}
module AccTrXConUsableBlocked where

open import Agda.Primitive
open import Agda.Builtin.Equality

-- createMissingTrXConClause ends in `usableAtModality IndexedClause mod rhs`
-- (Coverage/Cubical.hs:883), whose check runs under catchConstraint
-- (Irrelevance.hs:314).  `on`'s signature has the ambiguous constructor `var`
-- at a type only the use site fixes, so the level in `inl`'s type is an open
-- meta when the transpX clause for `inl refl` is generated: the usability
-- check is a constraint until `on d` is checked against `g`'s type.
-- (grammars Combinator.Grammars.PolyGrammar, `onVarEq`.)

data ⊥ : Set where

data _⊎_ {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

postulate V : Set

data Tok : Set where
  var : V → Tok

data Other : Set where
  var : V → Other

g : (v w : V) → (v ≡ w) ⊎ ((v ≡ w) → ⊥)
  → (_≡_ {A = Tok} (var v) (var w)) ⊎ ((_≡_ {A = Tok} (var v) (var w)) → ⊥)
g v w d = on d
  where
  on : (v ≡ w) ⊎ ((v ≡ w) → ⊥)
     → (var v ≡ var w) ⊎ ((var v ≡ var w) → ⊥)
  on (inl refl) = inl refl
  on (inr ne) = inr λ where refl → ne refl
