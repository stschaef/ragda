module RejMacroDeclareParamMeaning where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.String

_>>=_ = bindTC
_>>_ : {A B : Set} → TC A → TC B → TC B
m >> k = bindTC m λ _ → k

aux : String → Type → Term → TC Term
aux s ty t = do
  n ← freshName s
  declareDef (arg (arg-info visible (modality relevant quantity-ω)) n) ty
  defineFun n (clause [] [] t ∷ [])
  returnTC (def n [])

-- The parameters must keep their meaning in the declared definition: `pick`
-- is `b`, not `a`.
module P (A : Set) (a b : A) where
  macro
    pick : Term → TC ⊤
    pick hole = do
      ta ← quoteTC A
      vb ← quoteTC b
      t ← aux "pick" ta vb
      unify hole t

  y : A
  y = pick

  q : y ≡ a
  q = refl
