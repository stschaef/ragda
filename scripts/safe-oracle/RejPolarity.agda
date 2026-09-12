{-# OPTIONS --safe #-}
module RejPolarity where

postulate F : Set → Set
{-# POLARITY F ++ #-}
