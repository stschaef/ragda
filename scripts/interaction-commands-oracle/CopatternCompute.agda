-- recordExpressionsToCopatterns (RecordPatterns.hs:321): a definition whose
-- body is a record expression of a copattern eta record is stuck until
-- projected, so it does not unfold under C-c C-n
-- (test/interaction/CopatternTranslation).  The constructor written as a
-- function (`x , x`), an INLINE function and a record without eta unfold.
module CopatternCompute where

open import Agda.Builtin.Nat

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_

dup : ∀ {A} → A → A × A
dup x = record {fst = x; snd = x}

dup' : ∀ {A} → A → A × A
dup' x = x , x

nest : Nat → (Nat × Nat) × Nat
nest x = record { fst = record { fst = x ; snd = suc x } ; snd = x }

dupI : Nat → Nat × Nat
dupI x = record { fst = x ; snd = x }
{-# INLINE dupI #-}

record U : Set where
  no-eta-equality
  field
    u : Nat
open U

mkU : Nat → U
mkU n = record { u = n }

alias : Nat × Nat
alias = record { fst = 1 ; snd = 2 }

alias2 : ∀ {A} → A → A × A
alias2 = λ x → record { fst = x ; snd = x }
