module AccLambdaPartial where

open import ShowDef
open import Agda.Builtin.Bool

g : Nat → Nat → Nat
g a b = a
f : Nat → Nat
f = λ x → g x x

_ : defOf f ≡ "function (clause [] | [] = (lam v x. (def AccLambdaPartial.g vrw:(var 0 []) ∷ vrw:(var 0 []) ∷ []))) ∷ []"
_ = refl
