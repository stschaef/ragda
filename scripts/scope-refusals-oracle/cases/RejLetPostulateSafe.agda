{-# OPTIONS --safe #-}
module RejLetPostulateSafe where
f : Set
f = let postulate x : Set
    in x
