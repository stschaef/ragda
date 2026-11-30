module RejWithSortFolded where

open import Agda.Primitive

-- withFunctionType normalises the goal sorts included (With.hs:148,
-- `instance Normalise Type`/`Sort`, Reduce.hs:1360-1374), and abstracts the
-- with-expression from the sorts too.  The domain `T (δ x)` has the sort
-- `Set (lv (δ x .snd))`, stuck with `δ x` folded; its normal form mentions
-- `g x`.  (grammars Regex.Derivative: `δ-sound ⟨ d ⟩r c with d ≟ c`.)

data Bool : Set where
  true false : Bool

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ

postulate
  g : Bool → Bool
  P : (l : Level) → Set l

data R : Bool → Set where
  a : R true
  b : R false

pick : Bool → Σ Bool R
pick true = true , a
pick false = false , b

δ : Bool → Σ Bool R
δ x = pick (g x)

lv : ∀ {n} → R n → Level
lv a = lzero
lv b = lsuc lzero

T : (x : Σ Bool R) → Set (lv (x .snd))
T x = P (lv (x .snd))

test : (x : Bool) → Bool → T (δ x) → P (lsuc lzero)
test x with g x
... | true = λ _ p → p
... | false = λ _ p → p
