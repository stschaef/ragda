-- A hole inside a postponed application has no meta yet: asking for its
-- context is agda's NoActionForInteractionPoint error, and a give into the
-- other hole re-postpones the problem (test/interaction/Issue1083).
module BuriedHoleContext where

data Bool : Set where true false : Bool

T : Bool → Set
T true  = Bool → Bool
T false = Bool → Bool

postulate
  f : {x : Bool} → T x

test : (x : Bool) → T x
test true = f {!!}
test false = {!!}
