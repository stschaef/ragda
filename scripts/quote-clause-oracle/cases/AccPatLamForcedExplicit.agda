module AccPatLamForcedExplicit where

-- #5922's shape: the forced constructor arguments are explicit.
open import ShowDef
data Fin : Nat → Set where
  fz : (b : Nat)         → Fin (suc b)
  fs : (b : Nat) → Fin b → Fin (suc b)
h : (b : Nat) → Fin b → Nat
h b = λ { (fz _) → b ; (fs a x) → a }
_ : defOf h ≡ "function (clause b@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con AccPatLamForcedExplicit.Fin.fz vrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(var 0 []) ∷ [])) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 0 []) ∷ []) ∷ [])) ∷ (clause x@vrw:(def AccPatLamForcedExplicit.Fin vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 0 []) ∷ []) ∷ []) ∷ [] | vrw:(con AccPatLamForcedExplicit.Fin.fs vrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(var 1 []) ∷ [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (def Agda.Builtin.Nat.suc-0 vrw:(var 1 []) ∷ [])) ∷ [] [])) ∷ []"
_ = refl
