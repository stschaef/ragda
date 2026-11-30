open import GTLBase

-- A binder BEFORE the module application in a top-level module's
-- generalising telescope.  agda 2.9.0 dies with an internal error
-- (__IMPOSSIBLE__ at Rules/LHS.hs:685, exit 120), so there is no verdict to
-- agree with; ragda refuses (86).  Not a soundness row: it only pins that
-- ragda does not exit 0 where the reference does not.
module RejTopGenLetBinderFirst (k : Nat) (open R l renaming (s to s'; two to twice)) (q : Q l) where

t : P l
t = s'

d : Nat
d = twice + k
