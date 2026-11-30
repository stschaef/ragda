module RejGenLetOpenType where

open import GTLBase

module M (k : Nat) (open R l renaming (s to s'; two to twice)) (q : Q l) where
  t : P l
  t = s'

-- `M.t 7 q : P 3` for `q : Q 3`.
bad : (q : Q 3) → P 7
bad q = M.t 7 q
