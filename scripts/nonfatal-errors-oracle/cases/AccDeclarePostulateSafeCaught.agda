{-# OPTIONS --safe #-}
module AccDeclarePostulateSafeCaught where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
-- The postulate is declared inside a catchTC whose computation then fails:
-- the state is rolled back, the warning with it, and the handler defines p.
unquoteDecl p =
  catchTC
    (bindTC (declarePostulate (arg (arg-info visible (modality relevant quantity-ω)) p)
                              (def (quote Nat) [])) λ _ →
     typeError [])
    (bindTC (declareDef (arg (arg-info visible (modality relevant quantity-ω)) p)
                        (def (quote Nat) [])) λ _ →
     defineFun p (clause [] [] (lit (nat 4)) ∷ []))
r : p ≡ 4
r = refl
