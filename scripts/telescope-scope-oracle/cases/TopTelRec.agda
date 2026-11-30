open import Agda.Builtin.Equality
open import TopTelRecBase

-- Helper of the {Acc,Rej}TopTelRecord rows (not a row itself): a record
-- opened in the telescope, its fields used by a later binder and the body
-- (the shape of stdlib's `(Sem : Setoid a s) (open Setoid Sem using (…))`).
module TopTelRec
  (A : Set) (R : Pack A) (open Pack R using (pt) renaming (alt to other))
  (e : pt ≡ other)
  where

q : A
q = pt

q≡ : q ≡ other
q≡ = e
