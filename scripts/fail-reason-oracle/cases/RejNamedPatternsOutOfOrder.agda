module RejNamedPatternsOutOfOrder where
-- tag: WrongHidingInLHS
-- Issue4482: `{A = A}` after `{B = B}` is not in the hidden prefix that is
-- left, `{C}`, so the search fails before anything is inserted.

f : Set -> {A : Set} -> {B : Set} -> {C : Set} -> Set
f _ {B = B} {A = A} = B
