{-# OPTIONS --guarded #-}
-- Helper (not a row): the later modality, as in test/Succeed/LaterPrims.
module LibTick where

primitive
  primLockUniv : Set₁

postulate
  Tick : primLockUniv

▹_ : Set → Set
▹ A = (@tick t : Tick) → A

infixl 5 _$$_
_$$_ : {A : Set} → ▹ A → (@tick t : Tick) → A
f $$ t = f t

record R (A : Set) : Set where
  field
    fld : ▹ A
open R public
