-- An @-pattern inside a let-bound pattern: bindAsPatterns in Γ.Δ, carried
-- to Γ by updateContext sub (Rules/Term.hs:2032-2066).  The second
-- definition needs the as-binding's TYPE substituted too.
module AccLetAsPattern where

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

t : Σ Nat (λ _ → Σ Nat (λ _ → Nat))
t = 1 , 2 , 3

f : Nat
f = let p@(a , q@(b , c)) = t in fst q + snd p .snd * 10 + a * 100

_ : f ≡ 132
_ = refl

P : Set
P = Σ Nat (λ n → Σ Nat (λ m → n ≡ m))

g : (u : P) → fst u ≡ fst (snd u)
g u = let (n , q@(m , e)) = u in snd q
