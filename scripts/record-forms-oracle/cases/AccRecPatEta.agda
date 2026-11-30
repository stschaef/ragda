-- Record patterns on an eta record (Rules/LHS.hs splitCon with ambC =
-- Nothing, getRecordConstructor): fields in any order, an omitted visible
-- field is a wildcard, a dependent second field, and nesting.
module AccRecPatEta where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

swap : {A B : Set} → A × B → B × A
swap record { snd = b ; fst = a } = record { fst = b ; snd = a }

first : {A : Set} {B : A → Set} → Σ A B → A
first record { fst = a } = a

second : {A : Set} {B : A → Set} (p : Σ A B) → B (first p)
second record { snd = b } = b

thd : Nat × (Nat × Nat) → Nat
thd record { snd = record { snd = c } } = c

t1 : swap (1 , 2) ≡ (2 , 1)
t1 = refl

t2 : first {B = λ _ → Nat} (3 , 4) ≡ 3
t2 = refl

t3 : second {B = λ _ → Nat} (3 , 4) ≡ 4
t3 = refl

t4 : thd (1 , (2 , 3)) ≡ 3
t4 = refl
