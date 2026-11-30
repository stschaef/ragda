-- Agda issue #7805 (test/Succeed/Issue7805d's shape): a field whose type
-- computes to one with a hidden argument.  The binding's type is learnt
-- from the field (reallyDontExpandLast), and the deferred body then gets
-- its hidden lambda.  A field that depends on another is checked after it.
--
-- The plainer `it : {A : Set} → A → A ; it y = y` is a KNOWN over-reject
-- (exit 86, an unsolved sort meta of the binding's type; the same leak as
-- `let h x = x + 1 in h`), so it is not a row here.
module AccRecWhereImplicit where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

f : Nat → Set₁
f 0 = ∀ {x : Set} → x → x
f _ = Set

record Foo : Set₁ where
  field
    foo : Nat
    bar : f foo

test : Foo
test = record where
  bar x = x
  foo = 0

t : Foo.foo test ≡ 0
t = refl

u : Foo.bar test {Nat} 7 ≡ 7
u = refl
