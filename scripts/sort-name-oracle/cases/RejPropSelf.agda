{-# OPTIONS --prop #-}
-- `Prop : Set₁`, not `Prop : Prop`.
module RejPropSelf where

bad : Prop
bad = Prop
