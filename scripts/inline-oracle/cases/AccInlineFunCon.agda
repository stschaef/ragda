{-# OPTIONS --guardedness #-}
module AccInlineFunCon where
data Cmd : Set where
  say  : Cmd
  ask  : Cmd
data Unit : Set where tt : Unit
data Ans : Set where yes no : Ans
ret : Cmd → Set
ret say = Unit
ret ask = Ans
record ITree : Set where
  coinductive; constructor _>>=_
  field head : Cmd
        tail : ret head → ITree
open ITree
_>>_ : Cmd → ITree → ITree
c >> t = c >>= λ _ → t
{-# INLINE _>>=_ #-}
{-# INLINE _>>_ #-}
loop : ITree
loop = say >> (ask >>= λ _ → loop)
