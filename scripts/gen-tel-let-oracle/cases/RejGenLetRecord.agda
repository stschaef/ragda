module RejGenLetRecord where

open import GTLBase

module M {V : Value} (open Value V renaming (family to Val)) (k : Nat) (v : Val k) (q : Q l) where
  p0 : Val 0
  p0 = pt

-- The copy belongs to the V the module is applied to.
bad : (W W' : Value) (v : Value.family W 5) (q : Q 3) → Value.family W' 0
bad W W' v q = M.p0 {V = W} 5 v q
