-- `with e in eq` above a nested `with`: the ellipsis-expanded sub-clauses'
-- with-patterns are one flat list (lhsCoreWith, ConcreteToAbstract.hs:3786),
-- so insertInspects (Rules/Def.hs:514), mapped over the nested clauses too
-- (mapLHSCores, Rules/Def.hs:498), puts `eq` right after the outer
-- with-pattern.  stdlib Data.Fin.Permutation.Components
-- (transpose-transpose) failed with TooFewPatternsInWithClause.
module AccNestedWithIn where

open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

not : Bool → Bool
not true  = false
not false = true

-- Outer `in`, inner plain `with`.
t₁ : Bool → Bool → Nat
t₁ a b with not a in e
... | true = 0
... | false with not b
...   | true = 1
...   | false = 2

c₁ : t₁ true false ≡ 1
c₁ = refl

c₂ : t₁ true true ≡ 2
c₂ = refl

c₃ : t₁ false true ≡ 0
c₃ = refl

data Case (a b : Bool) : Set where
  left  : not a ≡ true → Case a b
  mid   : not a ≡ false → not b ≡ true → Case a b
  right : not a ≡ false → not b ≡ false → Case a b

-- Both `in`; the equations are used at their types.
t₂ : (a b : Bool) → Case a b
t₂ a b with not a in e
... | true = left e
... | false with not b in e′
...   | true = mid e e′
...   | false = right e e′

-- With `rewrite` in the nested clauses (the stdlib shape).
t₃ : (a b : Bool) → not a ≡ not a
t₃ a b with not a in e
... | true rewrite e = refl
... | false with not b in e′
...   | true rewrite e′ = refl
...   | false rewrite e | e′ = refl
