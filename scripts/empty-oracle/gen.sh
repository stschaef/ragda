#!/usr/bin/env bash
# Regenerates scripts/empty-oracle/cases/*.agda.  Each case is the shared
# prelude below plus one body; the module name is the file name.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
out="$here/cases"
mkdir -p "$out"
prelude='data ⊥ : Set where

data Bool : Set where
  false true : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Fin : Nat → Set where
  fzero : {n : Nat} → Fin (suc n)
  fsuc  : {n : Nat} → Fin n → Fin (suc n)

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : {n : Nat} → A → Vec A n → Vec A (suc n)

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
'
mk() { # name body
  { printf 'module %s where\n\n' "$1"; printf '%s\n' "$prelude"; printf '%s\n' "$2"; } > "$out/$1.agda"
}

# ---- accepted by agda: every constructor is refuted by the indices -------
mk AccFinZero 'f : Fin zero → ⊥
f ()'
mk AccZeroSuc 'f : {n : Nat} → zero ≡ suc n → ⊥
f ()'
mk AccFalseTrue 'f : false ≡ true → ⊥
f ()'
# The type mentions a pattern variable of the clause: the split runs over the
# whole context telescope, not just the absurd variable.
mk AccCtxVar 'f : (n : Nat) → zero ≡ suc n → ⊥
f n ()'
mk AccFinAfterSplit 'f : (n : Nat) → Fin n → Bool
f zero ()
f (suc n) i = true'
mk AccNestedAbsurd 'g : Fin (suc zero) → Bool
g fzero = true
g (fsuc ())'
# Conflict under injectivity: suc (suc n) vs suc zero.
mk AccDeepConflict 'f : {n : Nat} → suc (suc n) ≡ suc zero → ⊥
f ()'
# An eta record is empty when one of its fields is (checkEmptyTel).
mk AccEtaRecordField 'record R : Set where
  field
    a : Nat
    b : Fin zero

f : R → ⊥
f ()'
# Nested eta records, and an empty field whose type depends on an earlier one.
mk AccNestedRecord 'record S (n : Nat) : Set where
  field
    k : Nat
    v : zero ≡ suc k

record R : Set where
  field
    a : Bool
    s : S zero

f : R → ⊥
f ()'

# Coverage's inferred absurd clauses (`Coverage.hs:169`): the missing case
# `f false _` has an empty type in its telescope (Issue3407's shape).
mk AccInferAbsurd 'record ⊤ : Set where

T : Bool → Set
T false = ⊥
T true  = ⊤

f : (b : Bool) → T b → Bool
f true _ = true'
mk AccInferAbsurdIndexed 'f : (n : Nat) → zero ≡ suc n → Bool → Bool
f n p true = true'

# ---- rejected by agda: some constructor survives the split ----------------
# A missing case whose telescope is inhabited stays missing.
mk RejInferInhabited 'T : Bool → Set
T false = Nat
T true  = Bool

f : (b : Bool) → T b → Bool
f true _ = true'
mk RejInferSucSuc 'f : (n m : Nat) → suc n ≡ suc m → Bool → Bool
f n m p true = true'
mk RejFinSuc 'f : {n : Nat} → Fin (suc n) → ⊥
f ()'
mk RejVecSuc 'f : {A : Set} {n : Nat} → Vec A (suc n) → ⊥
f ()'
mk RejVecZero 'f : {A : Set} → Vec A zero → ⊥
f ()'
mk RejFinVar 'f : (n : Nat) → Fin n → ⊥
f n ()'
mk RejNat 'f : Nat → ⊥
f ()'
mk RejZeroZero 'f : zero ≡ zero → ⊥
f ()'
# Injectivity then Solution: suc n ≡ suc m unifies.
mk RejSucSuc 'f : {n m : Nat} → suc n ≡ suc m → ⊥
f ()'
mk RejVarEq 'f : {n : Nat} → n ≡ suc zero → ⊥
f ()'
mk RejPostulate 'postulate P : Set

f : P → ⊥
f ()'
mk RejFunType 'f : (Nat → ⊥) → ⊥
f ()'
# A record without eta is never empty (checkEmptyType`s `Fail`).
mk RejNoEtaRecord 'record R : Set where
  no-eta-equality
  field
    b : Fin zero

f : R → ⊥
f ()'
mk RejEtaRecordInhabited 'record R : Set where
  field
    a : Nat
    b : Fin (suc a)

f : R → ⊥
f ()'
# A constructorless type that is only one of two fields, behind a no-eta
# record: still not empty.
mk RejNestedNoEta 'record S : Set where
  no-eta-equality
  field
    v : ⊥

record R : Set where
  field
    s : S

f : R → ⊥
f ()'
# Two different constructors of a Prop are equal: not disjoint
# (test/Fail/Prop-NoDisjointConstructors.agda).
cat > "$out/RejPropConflict.agda" <<'EOF'
{-# OPTIONS --prop #-}
module RejPropConflict where

data TestProp : Prop where
  p₁ p₂ : TestProp

data _≡P_ {A : Prop} (x : A) : A → Set where
  refl : x ≡P x

f : {P : Prop} → p₁ ≡P p₂ → P
f ()
EOF
# --no-infer-absurd-clauses turns the inference off: the case is missing.
cat > "$out/RejNoInferAbsurd.agda" <<'EOT'
{-# OPTIONS --no-infer-absurd-clauses #-}
module RejNoInferAbsurd where

data ⊥ : Set where
record ⊤ : Set where
data Bool : Set where
  false true : Bool

T : Bool → Set
T false = ⊥
T true  = ⊤

f : (b : Bool) → T b → Bool
f true _ = true
EOT

# ---- split order: the precomputed-cover guard's isEmptyTel ----------------
# `split'` lets a neighbourhood the clauses do not mention through when its
# telescope is empty (`Coverage.hs:1426-1435`).  Without it, `cover` gives up
# on the first blocking variable (m) and splits on the next (n): the missing
# case {suc k} {m} {zero} then has the inhabitable telescope
# `suc k ≤ m`, `m ≤ zero`, and the definition was a CoverageIssue
# (ccl Cubical.Data.Nat.Order.Recursive ≤-trans).  The Rej twin makes
# `suc m ≤ zero` inhabited, so the case {suc k} {zero} is genuinely missing.
leq_prelude='record ⊤ : Set where

_≤_ : Nat → Nat → Set
zero  ≤ _     = ⊤'
leq_empty='
suc m ≤ zero  = ⊥
suc m ≤ suc n = m ≤ n

≤-trans : ∀ {k m n} → k ≤ m → m ≤ n → k ≤ n
≤-trans {zero} _ _ = _
≤-trans {suc k} {suc m} {suc n} = ≤-trans {k} {m} {n}'
leq_inhabited='
suc m ≤ zero  = ⊤
suc m ≤ suc n = m ≤ n

≤-trans : ∀ {k m n} → k ≤ m → m ≤ n → k ≤ n
≤-trans {zero} _ _ = _
≤-trans {suc k} {suc m} {suc n} = ≤-trans {k} {m} {n}'
mk AccInferSplitOrder "$leq_prelude$leq_empty"
mk RejInferSplitOrder "$leq_prelude$leq_inhabited"

# ---- --cubical (implies two-level): splitLast's Prop target ---------------
# Under --cubical every emptiness check that reached the splitter was refused
# ("isEmptyType under --two-level"), so an inferred absurd clause stayed a
# missing case: CoverageIssue on ccl Nat.Order.Recursive, List.FinData,
# Categories.Instances.Cospan.  checkFibrantSplit against the Prop target
# passes (Prop is fibrant, Δ₂ empty).  The Rej rows are inhabited types that
# must still not be inferred absurd: a Nat-valued T, Fin (suc n), a path type
# (not a datatype) and a higher inductive type.
mkc() { # name body
  { printf '{-# OPTIONS --cubical #-}\nmodule %s where\n\n' "$1"; printf '%s\n' "$prelude"
    printf 'open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path≡)\n\n'
    printf '%s\n' "$2"; } > "$out/$1.agda"
}
mkc AccCubInferAbsurd 'record ⊤ : Set where

T : Bool → Set
T false = ⊥
T true  = ⊤

f : (b : Bool) → T b → Bool
f true _ = true'
mkc AccCubInferSplitOrder "$leq_prelude$leq_empty"
mkc RejCubInferSplitOrder "$leq_prelude$leq_inhabited"
# Fin (length []) is Fin zero (ccl Cubical.Data.List.FinData lookup).
list_prelude='data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)
'
mkc AccCubInferFinZero "$list_prelude"'
lookup : {A : Set} (xs : List A) → Fin (length xs) → A
lookup (x ∷ xs) fzero    = x
lookup (x ∷ xs) (fsuc i) = lookup xs i'
# Fin (suc (length [])) is inhabited: the [] case is missing.
mkc RejCubInferFinSuc "$list_prelude"'
lookup : {A : Set} (xs : List A) → Fin (suc (length xs)) → Bool
lookup (x ∷ xs) i = true'
mkc AccCubAbsurdFinZero 'f : Fin zero → ⊥
f ()'
mkc RejCubAbsurdFinSuc 'f : {n : Nat} → Fin (suc n) → ⊥
f ()'
mkc RejCubInferInhabited 'T : Bool → Set
T false = Nat
T true  = Bool

f : (b : Bool) → T b → Bool
f true _ = true'
# A path type is not a datatype: never empty, even between distinct
# constructors.
mkc RejCubInferPath 'f : (b : Bool) → Path≡ b false → Bool
f false p = true'
mkc RejCubAbsurdPath 'f : Path≡ true false → ⊥
f ()'
hit='data S¹ : Set where
  base : S¹
  loop : Path≡ base base
'
mkc RejCubInferHIT "$hit"'
f : Bool → S¹ → Bool
f true _ = true'
mkc RejCubAbsurdHIT "$hit"'
f : S¹ → ⊥
f ()'
# An interval variable before the empty one (cubical
# Cubical.Data.Fin.Recursive.Properties, a pattern lambda under a path
# copattern `i`): checkEmptyTel reads `I` as Fail (isDatatype's NotADatatype,
# Coverage.hs:762, Empty.hs:94) and goes on to the next entry.  The Rej twins
# have an inhabited type after `I`, and an absurd pattern at `I` itself.
mkc AccCubInferAfterInterval 'open import Agda.Primitive.Cubical using (I)

data FinF (X : Set) : Set where
  zero : FinF X
  suc  : X → FinF X

f : I → FinF ⊥ → Bool
f i zero = true

g : I → FinF ⊥ → Bool
g i = λ { zero → true }'
mkc RejCubInferAfterInterval 'open import Agda.Primitive.Cubical using (I)

data FinF (X : Set) : Set where
  zero : FinF X
  suc  : X → FinF X

f : I → FinF Bool → Bool
f i zero = true'
mkc RejCubInferIntervalLast 'open import Agda.Primitive.Cubical using (I)

f : Bool → I → Bool
f true i = true'
mkc RejCubAbsurdInterval 'open import Agda.Primitive.Cubical using (I)

f : I → ⊥
f ()'

# ---- --two-level ---------------------------------------------------------
# Upstream's "TODO 2ltt: allows (Empty_fib -> Empty_strict) which is not
# conservative" (Coverage.hs:1218): the installed agda accepts an absurd
# pattern on a fibrant empty type with a strict codomain.  The Rej twin's
# fibrant type is inhabited.
mk2() { # name body
  { printf '{-# OPTIONS --two-level #-}\nmodule %s where\n\n' "$1"; printf '%s\n' "$prelude"
    printf '%s\n' "$2"; } > "$out/$1.agda"
}
mk2 AccTwoLevelFibToStrict 'data ⊥ˢ : SSet where

f : Fin zero → ⊥ˢ
f ()'
mk2 RejTwoLevelFibToStrict 'data ⊥ˢ : SSet where

f : Fin (suc zero) → ⊥ˢ
f ()'
