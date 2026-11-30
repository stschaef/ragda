module LetPlainBlocks where

-- The twin of LetEmptyBlocks: plain `let` declarations raise nothing.
_ = λ (let y = Set) → let z = y in z

_ = λ (A : Set) → let x : Set ; x = A in x
