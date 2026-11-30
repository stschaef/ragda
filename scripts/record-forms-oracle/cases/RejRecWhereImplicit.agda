-- AccRecWhereImplicit with the dependency broken: foo = 1 makes bar's type
-- Set, which `bar x = x` does not inhabit.
module RejRecWhereImplicit where

open import Agda.Builtin.Nat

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
  foo = 1
