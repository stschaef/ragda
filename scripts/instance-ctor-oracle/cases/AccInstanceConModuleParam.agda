module AccInstanceConModuleParam where

open import Agda.Builtin.Equality

module M (A : Set) where
  record Q : Set where
    instance constructor q

  it : {B : Set} {{x : B}} → B
  it {{x}} = x

  t : it {Q} ≡ q
  t = refl
