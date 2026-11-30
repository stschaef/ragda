module RejMismatchedBracketsThenScopeError where
-- tag: MismatchedBrackets

postulate A : Set

_ = notInScope {{ A ⦄
