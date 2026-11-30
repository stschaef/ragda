module WherePrivate where

-- The twin: a `private` directly in an anonymous `where` is useless (#7765).
postulate Nat : Set

f : Nat → Nat
f x = y
  where
    private
      y = x
