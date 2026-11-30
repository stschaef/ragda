module AccPatLamConParam where

-- The lambda's lifted parameter is applied to a constructor, suc x, when the
-- normal form is quoted: defApp contracts the data projection, suc-0 (suc x) = x
-- (canProject, #5922).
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
_ : (x : Nat) → normOf (k x) ≡ "(pat-lam (clause [] | vrw:(con AccPatLamConParam.Fin.zero hrw:(dot (var 0 [])) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(var 0 []) ∷ [])) ∷ (clause i@vrw:(def AccPatLamConParam.Fin vrw:(var 0 []) ∷ []) ∷ [] | vrw:(con AccPatLamConParam.Fin.suc hrw:(dot (var 1 [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 1 []) ∷ []) ∷ [])) ∷ [] [])"
_ = λ x → refl
