module AccPatLamEtaRecord where

-- The context variable is of an eta record type and the match refines its
-- first field: a record constructor pattern around a data constructor pattern.
open import ShowDef
data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)
record P : Set where
  constructor _,_
  field fst : Nat
        snd : Nat
open P
h : (p : P) → Fin (fst p) → Nat
h p = λ { zero → snd p ; (suc i) → fst p }
_ : defOf h ≡ "function (clause p@vrw:(def AccPatLamEtaRecord.P []) ∷ [] | vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con AccPatLamEtaRecord.Fin.zero hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(def AccPatLamEtaRecord.P.fst vrw:(var 0 []) ∷ []) ∷ [])) ∷ []) ∷ [] = (def AccPatLamEtaRecord.P.snd vrw:(var 0 []) ∷ [])) ∷ (clause i@vrw:(def AccPatLamEtaRecord.Fin vrw:(def Agda.Builtin.Nat.suc-0 vrw:(def AccPatLamEtaRecord.P.fst vrw:(var 0 []) ∷ []) ∷ []) ∷ []) ∷ [] | vrw:(con AccPatLamEtaRecord.Fin.suc hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(def AccPatLamEtaRecord.P.fst vrw:(var 1 []) ∷ []) ∷ [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(def Agda.Builtin.Nat.suc-0 vrw:(def AccPatLamEtaRecord.P.fst vrw:(var 1 []) ∷ []) ∷ []) ∷ [])) ∷ [] [])) ∷ []"
_ = refl
