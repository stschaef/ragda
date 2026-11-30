module LetUselessPrivate where

-- `private` on a let binding has no effect: UselessPrivate at the keyword
-- (checkLetDefInfo, ConcreteToAbstract.hs:1692), under the ScopeCheckExpr
-- frame of the `let`.  (test/Succeed/Issue6945.)
_ =
  let
    private
      x : Set _
      x = Set
  in x

postulate A : Set
_ = let private postulate y : A in y
