{-# OPTIONS --no-load-primitives #-}
-- 1lab's Prim.Type: the sorts and Level are bound by the file itself.
module AccNlpBasic where

{-# BUILTIN TYPE Type #-}
{-# BUILTIN SETOMEGA Typeω #-}
{-# BUILTIN PROP SProp #-}
{-# BUILTIN PROPOMEGA SPropω #-}
{-# BUILTIN STRICTSET SSet #-}
{-# BUILTIN STRICTSETOMEGA SSetω #-}

postulate
  Level : Type
  lzero : Level
  lsuc  : Level → Level
  _⊔_   : Level → Level → Level

{-# BUILTIN LEVELUNIV LevelUniv #-}
{-# BUILTIN LEVEL Level #-}
{-# BUILTIN LEVELZERO lzero #-}
{-# BUILTIN LEVELSUC lsuc #-}
{-# BUILTIN LEVELMAX _⊔_ #-}

data _≡_ {ℓ : Level} {A : Type ℓ} (x : A) : A → Type ℓ where
  refl : x ≡ x

data Bool : Type where
  true false : Bool

id : ∀ {ℓ} {A : Type ℓ} → A → A
id x = x

test : id true ≡ true
test = refl

big : Type (lsuc lzero)
big = Type

lvl : (ℓ : Level) → Type (lsuc ℓ)
lvl ℓ = Type ℓ

om : Typeω
om = ∀ ℓ → Type ℓ
