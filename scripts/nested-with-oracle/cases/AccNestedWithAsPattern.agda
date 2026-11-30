-- Upstream's Succeed/Issue3843: the nested with-clause inherits stripped
-- patterns from the as-pattern `x@(pack lx ox)`, which updateRHS
-- (Rules/Def.hs:745) must move into the outer with-clause's context before
-- the inner with-function is built.
module AccNestedWithAsPattern where

data _≡_ {a} {A : Set a} (x : A) : A → Set a where
  refl : x ≡ x

postulate
  ANY  : ∀{a} {A : Set a} → A
  Nat  : Set
  suc  : Nat → Nat
  diag : (x : Nat) → x ≡ x
  P    : Nat → Set
  Foo  : {x : Nat} (px : P x) → Set

record Pack (n : Nat) : Set where
  constructor pack
  field
    lv  : Nat
    ord : P lv
open Pack

pid : ∀ {n} (x : Pack n) → Pack n
pid (pack lx ox) = record { lv = lx ; ord = ox }

test : ∀ {n} (x : Pack (suc n)) → x ≡ pid x
test {n} x@(pack lx ox) with diag (lv x)
... | refl with Foo (ord x)
... | _ = ANY
