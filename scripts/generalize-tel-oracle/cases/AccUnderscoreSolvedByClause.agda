module AccUnderscoreSolvedByClause where
open import Agda.Primitive

private
  variable
    ℓ : Level
    A : Set ℓ

P : (A → A) → Set _
P _ = Set

Q : {ℓ : Level} {A : Set ℓ} → (A → A) → Set₁
Q = P
