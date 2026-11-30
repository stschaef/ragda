module GetInstancesBase where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Bool public
open import Agda.Builtin.List public
open import Agda.Builtin.Unit public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Reflection public

record C (A : Set) : Set where
  field c : Nat
open C public

instance
  cNat : C Nat
  cNat = record { c = 1 }

  cBool : C Bool
  cBool = record { c = 2 }

  cList : {A : Set} → C (List A)
  cList = record { c = 3 }

  cListNat : C (List Nat)
  cListNat = record { c = 4 }

vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

-- The created meta is solved by the first candidate, so nothing is left open.
solve : Term → List Term → TC ⊤
solve m (t ∷ _) = unify m t
solve m [] = returnTC tt

-- The candidates `getInstances` returns for a fresh meta of type `C A`.
macro
  cands : Term → Term → TC ⊤
  cands A g =
    bindTC (checkType unknown (def (quote C) (vArg A ∷ []))) λ where
      m@(meta x _) → bindTC (getInstances x) λ is →
        bindTC (solve m is) λ _ → bindTC (quoteTC is) λ q → unify g q
      _ → typeError []
