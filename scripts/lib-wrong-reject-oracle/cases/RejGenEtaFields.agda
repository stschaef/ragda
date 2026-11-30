-- stdlib Data.List.Fresh: a generalisable meta solved by eta-expansion passes
-- its field metas on to the generalisation (canGeneralize, Generalize.hs:356)
-- only if they share its checkpoint (withMetaInfo' in etaExpandMetaTCM,
-- MetaVars.hs:719).
module RejGenEtaFields where

open import Agda.Primitive renaming (Set to Type)
open import Agda.Builtin.Nat renaming (Nat to ℕ)

record ⊤ {a} : Set a where
  constructor tt

record _×_ {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  constructor _,_
  field fst : A
        snd : B

Levels : ℕ → Set
Levels zero    = ⊤
Levels (suc n) = Level × Levels n

⨆ : ∀ n → Levels n → Level
⨆ zero    _        = lzero
⨆ (suc n) (l , ls) = l ⊔ (⨆ n ls)

Sets : ∀ n (ls : Levels n) → Set (lsuc (⨆ n ls))
Sets zero    _        = ⊤
Sets (suc n) (l , ls) = Set l × Sets n ls

Arrows : ∀ n {r ls} → Sets n ls → Set r → Set (r ⊔ (⨆ n ls))
Arrows zero    _        b = b
Arrows (suc n) (a , as) b = a → Arrows n as b

infixr 0 _⇉_
_⇉_ : ∀ {n ls r} → Sets n ls → Set r → Set (r ⊔ (⨆ n ls))
_⇉_ = Arrows _

IUniversal : ∀ {i l} {I : Set i} → (I → Set l) → Set (i ⊔ l)
IUniversal P = ∀ {x} → P x

quantₙ : ∀ {r} → (∀ {i l} {I : Set i} → (I → Set l) → Set (i ⊔ l)) →
         ∀ n {ls} {as : Sets n ls} →
         Arrows n as (Set r) → Set (r ⊔ (⨆ n ls))
quantₙ Q zero     f = f
quantₙ Q (suc n)  f = Q (λ x → quantₙ Q n (f x))

∀[_] : ∀ {n ls r} {as : Sets n ls} → as ⇉ Set r → Set (r ⊔ (⨆ n ls))
∀[_] = quantₙ IUniversal _

Rel : ∀ {a} → Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Rel A ℓ = A → A → Set ℓ

private
  variable
    a r : Level
    A : Set a
    R : Rel A r

foo : (x : A) → ∀[_] {n = 2} R → Set
foo _ _ = ℕ

open import Agda.Builtin.Equality

foo2 : ∀[_] {n = 2} R → Set
foo2 _ = ℕ

use : Set
use = foo {R = λ (x y : ℕ) → x ≡ y} 0 (λ {x} {y} → refl)

use₂ : Set
use₂ = foo2 {R = λ (x y : ℕ) → ℕ} (λ {x} {y} → 0)
