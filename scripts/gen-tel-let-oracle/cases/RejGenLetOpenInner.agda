module RejGenLetOpenInner where

open import GTLBase

-- Inside the module the copy is `R.s l`, not `R.s k`.
module M (k : Nat) (open R l renaming (s to s')) (q : Q l) where
  t : P k
  t = s'
