module Main where
open import B

-- `secret` does not unfold outside its abstract block: agda rejects this.
t : secret ≡ 3
t = refl
