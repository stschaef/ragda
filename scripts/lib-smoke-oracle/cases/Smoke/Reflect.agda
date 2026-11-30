-- Helper (not a row): a reflection macro over names the prelude re-exports
-- under new spellings.  The pi it builds has a "_" binder, so unquoting it
-- runs pickName on ℕ (Nat, respelled by Smoke.Base); the name is only a
-- binder hint and nothing reads it back.
module Smoke.Reflect where

open import Smoke.Base
open import Agda.Builtin.Reflection public
  renaming (bindTC to _>>=_)

vArg : ∀ {a} {A : Set a} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

-- `endo A` is the type A → A, built by reflection.
macro
  endo : Term → Term → TC ⊤
  endo a hole = unify hole (pi (vArg a) (abs "_" a))

-- The n-fold iterate, at a type the macro made.
iter : ℕ → endo ℕ → endo ℕ
iter zero   f x = x
iter (1+ n) f x = f (iter n f x)

double : endo ℕ
double x = x +ℕ x
