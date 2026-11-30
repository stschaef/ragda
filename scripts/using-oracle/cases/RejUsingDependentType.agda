module RejUsingDependentType where

open import UsingBase

-- `w : T b` for the `b` of the same tuple; it is not a proof of `T true`.
Packed : Set
Packed = Σ Bool (λ b → T b × Nat)

bad : (p : Packed) → T true
bad p using b , w , n ← p = w
