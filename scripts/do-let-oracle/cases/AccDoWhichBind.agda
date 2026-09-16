-- WHICH `_>>=_` was chosen.  This is the headline row for `do` notation.
--
-- Two binds are in scope where the `do` block sits: a top-level one that
-- always yields `outer`, and a `let`-bound LOCAL one that always yields
-- `inner`.  The local one shadows, so upstream -- which resolves the operator
-- in the scope of the `do` block -- must pick it, and `test` must be `inner`.
--
-- The `let` is not decoration.  It makes the winning bind a *local variable*,
-- which is exactly the case a port that consulted a builtin table, or that
-- resolved the name against the top-level scope, would get wrong.  A `where`
-- block cannot be used for this: Agda calls redefining an in-scope `_>>=_`
-- `[ClashingDefinition]`, whether the redefinition is in a `where` block or a
-- nested module, and an `open` of a sibling module makes the name AMBIGUOUS
-- rather than shadowed.  Both were tried against `agda` 2.9.0 first; only the
-- `let` shadows.
--
-- The two binds have the SAME TYPE, so both readings typecheck and only the
-- *value* says which one ran.  Its twin `RejDoWhichBind` asserts the other
-- value and must be rejected.
--
-- No `Nat` arithmetic anywhere in this suite: `Agda.Builtin.Nat._+_` has
-- clauses that this build's coverage post-pass cannot yet discharge, so a
-- fixture that used it would stall on that instead and the row would say
-- nothing about the question it was written to ask.
module AccDoWhichBind where

open import Agda.Builtin.Equality

data Tag : Set where
  outer inner : Tag

_>>=_ : Tag → (Tag → Tag) → Tag
m >>= f = outer

test : Tag
test = let _>>=_ : Tag → (Tag → Tag) → Tag
           _>>=_ m f = inner
       in do x ← outer
             x

_ : test ≡ inner
_ = refl
