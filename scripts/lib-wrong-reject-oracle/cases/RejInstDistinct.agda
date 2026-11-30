-- stdlib System.Environment/System.Process: dropSameCandidates reduces the
-- winning instance in its own state before the fresh-meta test
-- (InstanceArguments.hs:851), so coerce-IO {{_}} and coerce-refl, both
-- TrustMe, are one solution, not an ambiguity.
module RejInstDistinct where

open import Agda.Primitive

private
  variable
    a b c d : Level
    A : Set a
    B : Set b

data Coercible (A : Set a) (B : Set b) : Set where
  TrustMe : Coercible A B
  Other   : Coercible A B

postulate coerce : {{_ : Coercible A B}} → A → B

Coercible₁ : ∀ a c → (T : Set a → Set b) (U : Set c → Set d) → Set _
Coercible₁ _ _ T U = ∀ {A B} → {{_ : Coercible A B}} → Coercible (T A) (U B)

data Maybe {a} (A : Set a) : Set a where
  nothing : Maybe A
  just : A → Maybe A

postulate
  IO : ∀ {a} → Set a → Set a
  String : Set

instance
  coerce-maybe : Coercible₁ a b Maybe Maybe
  coerce-maybe = TrustMe

  coerce-IO : Coercible₁ a b IO IO
  coerce-IO = TrustMe

  coerce-refl : Coercible A A
  coerce-refl = Other

postulate
  prim : String → IO (Maybe String)
  lift : ∀ {a} {A : Set a} → IO A → IO A

lookupEnv : String → IO (Maybe String)
lookupEnv var = lift (coerce (prim var))
