{-# OPTIONS --cubical #-}
-- A pattern-matching lambda that is a cubical system quotes as
-- `def (quote x) (drop n ts)`, n = getDefFreeVars x (Quote.hs:288-291): its
-- funExtLam has a system, so neither pat-lam arm (Quote.hs:271, 281) applies.
module RejSystemLamQuoteOutside where

open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC

len : List (Arg Term) → Nat
len [] = 0
len (_ ∷ xs) = suc (len xs)

-- 100 + the number of arguments of a `def`, 200 for a `pat-lam`, 300 otherwise.
macro
  shape : Term → Term → TC ⊤
  shape t hole = normalise t >>= λ where
    (def _ args)   → unify hole (lit (nat (100 + len args)))
    (pat-lam _ _)  → unify hole (lit (nat 200))
    _              → unify hole (lit (nat 300))

module N (b : Bool) where
  P : (i : I) → Partial (i ∨ ~ i) Bool
  P i = λ { (i = i0) → b ; (i = i1) → true }

  -- Inside the module its parameter is dropped.
  inside : (i : I) → shape (P i) ≡ 101
  inside i = refl

-- Outside, the parameter is an argument.
outside : (i : I) → shape (N.P false i) ≡ 101
outside i = refl
