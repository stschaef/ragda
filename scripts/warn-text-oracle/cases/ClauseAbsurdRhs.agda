module ClauseAbsurdRhs where

-- AbsurdPatternRequiresAbsentRHS under `CheckClause` (Rules/Def.hs:776):
-- the frame `when checking that the clause … has type …`
-- (Pretty/Call.hs:47) prints the clause through abstractToConcrete.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data ⊥ : Set where

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infix 4 _≤_

f : ⊥ → Nat
f () = 3

-- Constructor patterns, hidden arguments, an operator in the type and an
-- application on the right.
g : {A : Set} (x : A) → 2 ≤ 1 → x ≡ x → Nat
g {A} x (s≤s ()) refl = f (g x _ refl) + 1

-- An infix definition.
_!_ : ⊥ → Nat → Nat
() ! n = suc n
