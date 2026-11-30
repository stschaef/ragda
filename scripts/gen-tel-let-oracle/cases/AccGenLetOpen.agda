module AccGenLetOpen where

open import GTLBase

-- A module application in a generalising module telescope, its argument the
-- generalised variable itself.  The copies are abstracted over the
-- generalisation record; uses after the telescope see it through ρ.
module M (k : Nat) (open R l renaming (s to s'; two to twice)) (q : Q l) where
  t : P l
  t = s'

  d : Nat
  d = twice + k

chk : (q : Q 3) → P 3
chk q = M.t 7 q

-- twice is l + l = 6, k is 7.
val : (q : Q 3) → M.d 7 q ≡ 13
val q = refl

neutral : (k n : Nat) (q : Q n) → M.d k q ≡ (n + n) + k
neutral k n q = refl
