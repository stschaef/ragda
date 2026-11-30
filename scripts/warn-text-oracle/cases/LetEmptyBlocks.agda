module LetEmptyBlocks where

-- A warning the declarations of a `let` raise is under `ScopeCheckExpr`,
-- whose frame prints the expression: the `let` itself, or the whole lambda
-- for a `let` in its binder.  (test/Succeed/Issue2759.)
_ = λ (let abstract) → let instance in Set

_ = λ (A : Set) → let mutual in A
