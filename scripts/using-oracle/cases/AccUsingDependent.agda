module AccUsingDependent where

open import UsingBase

-- The types of later pattern variables mention earlier ones (the shape of
-- stdlib Data.Tree.AVL.Indexed's `using k₁ , l<k₁ , t₂ ← headTail t₁₂`).
Packed : Set
Packed = Σ Nat (λ n → Σ Bool (λ b → T b × Vec Bool n))

len : ∀ {n} → Vec Bool n → Nat
len {n} _ = n

unpack : (p : Packed) → Σ Bool T
unpack p using n , b , w , v ← p = b , w

size : Packed → Nat
size p using n , b , w , v ← p = len v

ex : Packed
ex = 2 , true , tt , (true ∷ false ∷ [])

chk₁ : fst (unpack ex) ≡ true
chk₁ = refl

chk₂ : size ex ≡ 2
chk₂ = refl

-- The clause's own pattern variables are refined before the `using`.
measured : ∀ {n} → Vec Bool n → Σ Nat (λ m → m ≡ n)
measured {n} xs = n , refl

tail-len : ∀ {n} → Vec Bool (suc n) → Σ Nat (λ m → m ≡ n)
tail-len (x ∷ xs) using m , e ← measured xs = m , e
