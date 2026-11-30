module AccQNameWord64sScope where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Word
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
open import Agda.Builtin.String
open import Agda.Primitive
import Agda.Builtin.Maybe as Mb

variable
  ℓ : Level
  X Y : Set ℓ

postulate
  A B : Set
  a : A

data Vec (Z : Set) : Nat → Set where
  []  : Vec Z zero
  _∷_ : ∀ {n} → Z → Vec Z n → Vec Z (suc n)

infixr 5 _∷_

record Pair (P Q : Set) : Set where
  constructor _,,_
  field
    fst' : P
    snd' : Q
  swap : Pair Q P
  swap = record { fst' = snd' ; snd' = fst' }

open Pair public

record Wrap : Set where
  field unwrap : Nat

module M (n : Nat) where
  g : Nat
  g = n
  module Inner where
    h : Nat
    h = suc n

module N = M 3

open M 4 renaming (g to g4)

pattern two = suc (suc zero)

mutual
  even : Nat → Bool
  even zero = true
  even (suc n) = odd n

  odd : Nat → Bool
  odd zero = false
  odd (suc n) = even n

interleaved mutual
  data T : Set
  data U : Set
  data T where
    t0 : T
  data U where
    u0 : T → U

k : X → X
k x = x

l : Nat → Nat
l n with n
... | zero = 0
... | suc m = m

wh : Nat → Nat
wh n = go n
  where
    go : Nat → Nat
    go x = x

el : Nat → Nat
el = λ where
  zero → 1
  (suc n) → n

abstract
  ab : Nat
  ab = 3

private
  pv : Nat
  pv = 4

opaque
  op : Nat
  op = 5

instance
  inst : Wrap
  inst = record { unwrap = 1 }

lt : Nat
lt = let y = 3 in y

copat : Pair Nat Nat
copat .fst' = 1
copat .snd' = 2

unquoteDecl uq = bindTC (declareDef (arg (arg-info visible (modality relevant quantity-ω)) uq) (def (quote Nat) [])) λ _ →
  defineFun uq (clause [] [] (lit (nat 0)) ∷ [])

after : Nat
after = 7

w : Name → Nat
w x = primWord64ToNat (fst (primQNameToWord64s x))

all : List Nat
all = w (quote A) ∷ w (quote B) ∷ w (quote a) ∷ w (quote Vec) ∷ w (quote Vec.[]) ∷ w (quote Vec._∷_)
    ∷ w (quote Pair) ∷ w (quote _,,_) ∷ w (quote fst') ∷ w (quote snd') ∷ w (quote Pair.swap)
    ∷ w (quote Wrap) ∷ w (quote Wrap.unwrap) ∷ w (quote M.g) ∷ w (quote M.Inner.h) ∷ w (quote N.g) ∷ w (quote N.Inner.h)
    ∷ w (quote g4) ∷ w (quote even) ∷ w (quote odd) ∷ w (quote T) ∷ w (quote U) ∷ w (quote t0) ∷ w (quote u0)
    ∷ w (quote k) ∷ w (quote l) ∷ w (quote wh) ∷ w (quote el) ∷ w (quote ab) ∷ w (quote pv) ∷ w (quote op)
    ∷ w (quote inst) ∷ w (quote lt) ∷ w (quote copat) ∷ w (quote uq) ∷ w (quote after) ∷ w (quote w)
    ∷ w (quote Mb.Maybe) ∷ w (quote Mb.just) ∷ w (quote Σ) ∷ w (quote fst) ∷ w (quote tt) ∷ w (quote Word64)
    ∷ w (quote primQNameToWord64s) ∷ w (quote Set) ∷ w (quote _≡_) ∷ w (quote refl) ∷ []

test : all ≡ (8 ∷ 10 ∷ 12 ∷ 16 ∷ 20 ∷ 24 ∷ 30 ∷ 46 ∷ 40 ∷ 42 ∷ 44 ∷ 48 ∷ 52 ∷ 60 ∷ 64 ∷ 68 ∷ 72 ∷ 76 ∷ 84 ∷ 86 ∷ 92 ∷ 94 ∷ 96 ∷ 98 ∷ 100 ∷ 104 ∷ 118 ∷ 130 ∷ 136 ∷ 138 ∷ 140 ∷ 142 ∷ 144 ∷ 148 ∷ 150 ∷ 154 ∷ 156 ∷ 10 ∷ 16 ∷ 14 ∷ 28 ∷ 8 ∷ 6 ∷ 36 ∷ 6 ∷ 12 ∷ 20 ∷ [])
test = refl
