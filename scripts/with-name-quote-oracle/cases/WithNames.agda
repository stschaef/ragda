module WithNames where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.String
open import Agda.Builtin.Sigma

_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC

variable
  A B : Set

not : Bool → Bool
not true = false
not false = true

-- Several clauses, a where block with its own with, a nested with.
f : Nat → Bool → Bool
f zero b with not b
... | true  = false
... | false = true
f (suc n) b with not b | h n
  where
  h : Nat → Bool
  h m with not b
  ... | c = c
... | true  | d with not d
... | e = e
f (suc n) b | false | d = d

module P (x : Nat) {C : Set} (c : C) where
  g : (n m : Nat) (Q : Nat → Set) → n ≡ m → m ≡ x → Q x → Q n
  g n m Q p q y rewrite p | q = y

  k : Bool → C
  k b with not b in eq
  ... | true  = c
  ... | false = c

record R : Set where
  field r : Bool
  s : Bool
  s with not r
  ... | b = b

i : {A : Set} → A → Bool → A
i a b with b
... | _ = a

macro
  wname : Name → Term → TC ⊤
  wname x hole = getDefinition x >>= λ where
    (function (clause _ _ (def w _) ∷ _)) → unify hole (lit (string (primShowQName w)))
    _ → typeError (strErr "no with-function" ∷ [])
  wname2 : Name → Term → TC ⊤
  wname2 x hole = getDefinition x >>= λ where
    (function (_ ∷ clause _ _ (def w _) ∷ _)) → unify hole (lit (string (primShowQName w)))
    _ → typeError (strErr "no with-function" ∷ [])

names : List String
names = wname f ∷ wname2 f ∷ wname P.g ∷ wname P.k ∷ wname R.s ∷ wname i ∷ []

-- A rewrite whose right-hand side and where block bind names (the rewrite's
-- function is named after them), a rewrite followed by a with, an inversion.
m : (n k : Nat) (Q : Nat → Set) → n ≡ k → Q k → Q n
m n k Q p y rewrite p = (λ z → z) w
  where
  w : Q k
  w = y

o : (n k : Nat) (Q : Nat → Set) → n ≡ k → Q k → Bool → Q n
o n k Q p y b rewrite p with not b
... | c = y

data Wrap : Set where
  wrap : Bool → Wrap

q : Bool → Bool
q b with wrap c ← wrap (not b) = c

macro
  -- The with-function called by the with-function of `x`.
  wdeep : Name → Term → TC ⊤
  wdeep x hole = getDefinition x >>= λ where
    (function (clause _ _ (def w _) ∷ _)) → getDefinition w >>= λ where
      (function (clause _ _ (def v _) ∷ _)) → unify hole (lit (string (primShowQName v)))
      _ → typeError (strErr "no inner with-function" ∷ [])
    _ → typeError (strErr "no with-function" ∷ [])

names2 : List String
names2 = wname m ∷ wname o ∷ wdeep o ∷ wname q ∷ []
