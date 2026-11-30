{-# OPTIONS --safe #-}
module RejPostulate where

data Empty : Set where

postulate inhabitant : Empty
