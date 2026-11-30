{-# OPTIONS --cubical #-}
module RejPLCatHom where
-- Census #14 (Cubical.Categories.Functor.Base), from the coordinator:
-- `_[_,_]` is projection-like upstream (principal argument C : Category),
-- so its level parameters are dropped and never constrain D's generalised
-- level metas; kept, they leave 2 metas unsolved (exit 86).  Also needs
-- generalisation's noMutualBlock (Generalize.hs:937) and instantiateFull'd
-- clause bodies for `seq'` to be projection-like as upstream's is.
open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

isProp : ∀ {ℓ} → Set ℓ → Set ℓ
isProp A = (x y : A) → x ≡ y
isSet : ∀ {ℓ} → Set ℓ → Set ℓ
isSet A = (x y : A) → isProp (x ≡ y)

postulate
  isProp→PathP : ∀ {ℓ} {B : I → Set ℓ} → ((i : I) → isProp (B i))
               → (b0 : B i0) (b1 : B i1) → PathP B b0 b1

private variable
  ℓ ℓ' : Level

record Category ℓ ℓ' : Set (lsuc (ℓ ⊔ ℓ')) where
  no-eta-equality
  field
    ob : Set ℓ
    Hom[_,_] : ob → ob → Set ℓ'
    id : ∀ {x} → Hom[ x , x ]
    _⋆_ : ∀ {x y z} → Hom[ x , y ] → Hom[ y , z ] → Hom[ x , z ]
    isSetHom : ∀ {x y} → isSet Hom[ x , y ]
open Category

_[_,_] : (C : Category ℓ ℓ') → (x y : C .ob) → Set ℓ'
_[_,_] = Hom[_,_]

seq' : ∀ (C : Category ℓ ℓ') {x y z} (f : C [ x , y ]) (g : C [ y , z ]) → C [ x , z ]
seq' C = C ._⋆_

infixl 15 seq'
syntax seq' C f g = f ⋆⟨ C ⟩ g

private variable
  ℓC ℓC' ℓD ℓD' : Level

record Functor (C : Category ℓC ℓC') (D : Category ℓD ℓD') : Set (ℓC ⊔ ℓC' ⊔ ℓD ⊔ ℓD') where
  no-eta-equality
  field
    F-ob  : C .ob → D .ob
    F-hom : {x y : C .ob} → C [ x , y ] → D [ F-ob x , F-ob y ]
    F-id  : {x : C .ob} → F-hom (C .id) ≡ D .id {x = F-ob x}
open Functor

private variable
  C D : Category ℓ ℓ'

postulate
  T2 : (x : ob D) → PathP (λ i → D [ x , x ]) (D .id) (D .id) → Set

-- The Rej twin: the reconstructed Hom-set must be the principal argument's,
-- at the arguments given.
bad : (E : Category lzero lzero) (x y : E .ob) → E [ x , y ] ≡ E [ y , x ]
bad E x y = refl
