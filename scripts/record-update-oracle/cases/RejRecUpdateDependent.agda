module RejRecUpdateDependent where
open import RecUpdateBase

p : Σ Nat Is1
p = 1 , is1

-- `snd = snd p : Is1 1` no longer fits `Is1 2`.
q : Σ Nat Is1
q = record p { fst = 2 }
