open import GTLBase

-- Helper of {Acc,Rej}TopGenLet (not a row itself): a TOP-LEVEL module, which
-- gets no wrapper modules, with the module application at the head of its
-- generalising telescope.
module TopGenLet (open R l renaming (s to s'; two to twice)) (k : Nat) (q : Q l) where

t : P l
t = s'

d : Nat
d = twice + k
