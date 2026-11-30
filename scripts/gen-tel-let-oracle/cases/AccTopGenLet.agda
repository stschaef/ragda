module AccTopGenLet where

open import GTLBase
import TopGenLet as T

chk : (q : Q 3) → P 3
chk q = T.t 7 q

neutral : (k n : Nat) (q : Q n) → T.d k q ≡ (n + n) + k
neutral k n q = refl
