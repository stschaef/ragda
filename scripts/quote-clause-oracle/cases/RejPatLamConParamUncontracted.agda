module RejPatLamConParamUncontracted where

-- AccPatLamConParam with every projection left uncontracted:
-- `Def suc-0 [suc x]` where agda has `x`.
-- Must not be provable.
open import ShowDef
data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)
h : (n : Nat) → Fin n → Nat
h n = λ { zero → n ; (suc i) → suc n }
macro
  normOf : Term → Term → TC ⊤
  normOf t hole = normalise t >>= λ v → unify hole (lit (string (showTerm v)))
k : (x : Nat) → Fin (suc x) → Nat
k x = h (suc x)
_ : (x : Nat) → normOf (k x) ≡ "(pat-lam (clause [] | vrw:(con RejPatLamConParamUncontracted.Fin.zero hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 0 []) ∷ []) ∷ [])) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(def Agda.Builtin.Nat.suc-0 vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 0 []) ∷ []) ∷ []) ∷ [])) ∷ (clause i@vrw:(def RejPatLamConParamUncontracted.Fin vrw:(def Agda.Builtin.Nat.suc-0 vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 0 []) ∷ []) ∷ []) ∷ []) ∷ [] | vrw:(con RejPatLamConParamUncontracted.Fin.suc hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 1 []) ∷ []) ∷ [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(def Agda.Builtin.Nat.suc-0 vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 1 []) ∷ []) ∷ []) ∷ []) ∷ [])) ∷ [] [])"
_ = λ x → refl
