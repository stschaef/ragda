-- `{-# BUILTIN NATPLUS #-}` *reclassifies* the `Defn::Function` that
-- `checkFunDef` built into a `Defn::Primitive` carrying the same clauses
-- (`Rules/Builtin.hs`'s `BuiltinPrim` arm).  The coverage checker ran on those
-- clauses; `PrimitiveData::covered` is what says so afterwards.  Without it the
-- post-pass audit refuses this file -- and with it, every file that
-- transitively imports `Agda.Builtin.Nat`.
module AccBuiltinPrimCover where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
{-# BUILTIN NATURAL Nat #-}

_+_ : Nat → Nat → Nat
zero  + m = m
suc n + m = suc (n + m)
{-# BUILTIN NATPLUS _+_ #-}

three : Nat
three = suc zero + suc (suc zero)
