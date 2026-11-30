-- A hole applied to an argument is in function position (the hole's own
-- scope, set by checkOrInferMeta): the given operator application comes
-- back parenthesised (test/interaction/Issue7807).
module GiveHeadParen where

postulate
  _∘_ : (Set → Set) → (Set → Set) → Set → Set
  F : Set → Set
  A : Set

x : Set
x = {!!} A
