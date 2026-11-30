module AccModParam where

open import ShowDef
open import Agda.Builtin.Bool

module M (A : Set) where
  g : A → A
  g x = x
f : Nat → Nat
f = M.g Nat

_ : defOf f ≡ "function (clause [] | [] = (def AccModParam.M.g vrw:(def Agda.Builtin.Nat.Nat []) ∷ [])) ∷ []"
_ = refl
