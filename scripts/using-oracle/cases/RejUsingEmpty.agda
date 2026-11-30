module RejUsingEmpty where

open import UsingBase

-- A `using` binds; it does not refine.  `w : T b` with `b` a projection of
-- `p` is no proof of ⊥ even though the clause ends in `false`-looking data.
Packed : Set
Packed = Σ Bool (λ b → T b)

bad : (p : Packed) → fst p ≡ false → ⊥
bad p e using b , w ← p = w
