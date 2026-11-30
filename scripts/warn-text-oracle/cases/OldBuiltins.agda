module OldBuiltins where

-- OldBuiltin (Rules/Builtin.hs:905-909): ZERO, SUC, NIL, CONS and REFL only
-- warn, with the CheckPragma frame.  One name is spelled qualified.
data Nat : Set where
  zero : Nat
  suc  : (n : Nat) → Nat

{-# BUILTIN NATURAL Nat #-}
{-# BUILTIN ZERO zero #-}
{-# BUILTIN SUC suc #-}

module L where
  data List (A : Set) : Set where
    []  : List A
    _∷_ : A → List A → List A

{-# BUILTIN LIST L.List #-}
{-# BUILTIN NIL L.[] #-}
{-# BUILTIN CONS L._∷_ #-}

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

{-# BUILTIN EQUALITY _≡_ #-}
{-# BUILTIN REFL refl #-}

foo : Nat
foo = 13
