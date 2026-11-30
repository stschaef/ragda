{-# OPTIONS --cubical #-}

-- A generalising module telescope whose levels come from *unnamed* metas
-- (`A.ℓ`, `B.ℓ'`: the variables `ℓ`, `ℓ'` are never written in the
-- telescope).  Generalize.hs:198-201 still gives those parameters context
-- names (fresh, not in scope), so a reflected term that mentions them
-- (`quoteTC`/`normalise` below gives `var A.ℓ`) unquotes back to them.
-- Reduced from Cubical.Foundations.Path's flipSquareEquiv (`unquoteDef`
-- inside `module _ {a₀₀ a₀₁ : A} …`).  This is the Rej twin: it asks for
-- the *other* level, B.ℓ', which agda rejects (UnequalTerms B.ℓ' A.ℓ).

module RejUnquoteGenParamLevel where

open import Agda.Primitive
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Cubical.Path

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

lvlOf : {l : Level} {X : Set l} → X → Level
lvlOf {l} _ = l

defLvl : {l : Level} {X : Set l} → Name → X → TC ⊤
defLvl n x =
  bindTC (quoteTC (lvlOf x)) λ t →
  bindTC (normalise t) λ t' →
  defineFun n (clause [] [] t' ∷ [])

module _ {a : A} {b : B} where
  f : Level
  unquoteDef f = defLvl f a

  test : f ≡ lvlOf b
  test = λ _ → lvlOf b
