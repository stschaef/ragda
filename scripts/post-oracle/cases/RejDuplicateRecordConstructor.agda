-- gatherRecordDirectives keeps the first constructor directive; the
-- second is ignored (DuplicateRecordDirective), so mk₂ is not in scope.
module RejDuplicateRecordConstructor where

record R : Set₁ where
  constructor mk₁
  constructor mk₂
  field A : Set

x : Set → R
x = mk₂
