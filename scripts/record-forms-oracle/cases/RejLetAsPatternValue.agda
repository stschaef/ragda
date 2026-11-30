-- AccLetAsPattern's f at 112, the value it gets when the as-bindings are
-- carried to Γ by the substitution in the wrong order (not reversed).
module RejLetAsPatternValue where

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

t : Σ Nat (λ _ → Σ Nat (λ _ → Nat))
t = 1 , 2 , 3

f : Nat
f = let p@(a , q@(b , c)) = t in fst q + snd p .snd * 10 + a * 100

_ : f ≡ 112
_ = refl
