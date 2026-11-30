module AccGenLetPlain where

open import GTLBase

-- A plain `let` in a generalising module telescope (#3470): its value
-- mentions a parameter and the generalised variable.
module M (k : Nat) (let m = k + l) (q : Q l) (e : m ≡ m) where
  d : Nat
  d = m

val : (q : Q 3) → M.d 7 q refl ≡ 10
val q = refl

neutral : (k n : Nat) (q : Q n) → M.d k q refl ≡ k + n
neutral k n q = refl
