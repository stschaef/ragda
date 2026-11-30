module Main where
open import B

-- Precedence from the import decides the parse: 1 ⊕ (2 ⊗ 3) = 7.
t : 1 ⊕ 2 ⊗ 3 ≡ 7
t = refl

u : (if 1 then 5 else 6) ≡ 5
u = refl

v : ⌊ ⟨ 4 ⟩ ⌋ ≡ 4
v = refl
