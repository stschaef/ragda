module WhereModulePrivate where

-- A `private` in a module inside an anonymous `where` is not useless:
-- entering a module clears eCheckingWhere (ConcreteToAbstract.hs:1325), so
-- the #7765 warning for a `private` directly in a `where` is not raised.
postulate Nat : Set

f : Nat → Nat
f x = z
  where
    module _ where
      private
        y = x
      z = y
