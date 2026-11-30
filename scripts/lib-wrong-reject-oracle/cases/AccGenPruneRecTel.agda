-- stdlib Data.List.Fresh.Relation.Unary.Any: pruneUnsolvedMetas assigns
-- across the GenRec variable, eta-expanding it; that needs the record
-- telescope abstracted over the context while it is still the dummy
-- (addConstant' + instance Abstract Defn, Substitute.hs:743).
module AccGenPruneRecTel where

open import Agda.Primitive

record ⊤ {a} : Set a where
  constructor tt

record _×_ {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  constructor _,_
  field fst : A
        snd : B

Rel : ∀ {a} → Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Rel A ℓ = A → A → Set ℓ

private
  variable
    a p r : Level
    A : Set a
    R : Rel A r
    x : A

module _ (A : Set a) (R : Rel A r) where

  data List# : Set (a ⊔ r)
  fresh : A → List# → Set r

  data List# where
    []   : List#
    cons : (x : A) (xs : List#) → fresh x xs → List#

  fresh a []           = ⊤
  fresh a (cons x xs _) = R a x × fresh a xs

_#[_]_ : A → (R : Rel A r) → List# A R → Set r
x #[ R ] xs = fresh _ R x xs

private
  variable
    xs : List# A R
    pr : x #[ R ] xs
    P : A → Set p

module _ {A : Set a} {R : Rel A r} (P : A → Set p) where

  data Any : List# A R → Set (p ⊔ a ⊔ r) where
    here  : P x → Any (cons x xs pr)
    there : Any xs → Any (cons x xs pr)

module _ {pr : x #[ R ] xs} where

  head : Any P (cons x xs pr) → Set₁
  head _ = Set

open import Agda.Builtin.Equality

hd : ∀ {A : Set} {R : Rel A lzero} {x : A} {xs : List# A R} {pr : x #[ R ] xs} → Any (λ _ → A) (cons x xs pr) → A
hd (here a)  = a
hd {x = x} (there p) = x

data N : Set where
  z : N

test : hd {R = λ _ _ → ⊤} {x = z} {xs = []} {pr = tt} (here z) ≡ z
test = refl
