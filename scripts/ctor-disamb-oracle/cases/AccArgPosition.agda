-- The ambiguous constructor is an *argument*, so the expected type comes from
-- the enclosing application's domain rather than from a type signature, and
-- it arrives with a `Pi` telescope in front of it that `telViewPath` peels.
module AccArgPosition where

data Bool : Set where
  true false : Bool

data A : Set where
  c : A

data B : Set where
  c : B

useA : A → Bool
useA c = true

useB : B → Bool
useB c = false

ok1 : Bool
ok1 = useA c

ok2 : Bool
ok2 = useB c
