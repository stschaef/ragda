-- The twin of RejPatternLambdaDomainSolvedLater: `pair` solves the
-- domain to a pair type, and the postponed lambda then checks
-- (test/../Cubical/Functions/Fibration's `λ (v , w) → ...` shape).
module AccPatternLambdaDomainSolvedLater where

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

app : {A : Set} → (A → Nat) → A → Nat
app f a = f a

pair : Σ Nat (λ _ → Nat)
pair = 1 , 2

test : app (λ (x , y) → x) pair ≡ 1
test = refl
