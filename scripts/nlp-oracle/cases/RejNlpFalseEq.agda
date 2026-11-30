{-# OPTIONS --no-load-primitives #-}
-- The self-bound sorts must still keep distinct constructors apart.
module RejNlpFalseEq where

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

test : true ≡ false
test = refl
