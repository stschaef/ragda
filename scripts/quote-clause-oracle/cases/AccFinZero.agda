module AccFinZero where

open import ShowDef
open import Agda.Builtin.Bool

data Fin : Nat → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)
f : Fin 0 → Nat
f ()

_ : defOf f ≡ "function (absurd-clause ()@vrw:(def AccFinZero.Fin vrw:(lit nat 0) ∷ []) ∷ [] | vrw:(absurd 0) ∷ []) ∷ []"
_ = refl
