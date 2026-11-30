module RejAliasTopNoExpandUse where

data N : Set where
  z : N
  s : N → N

data M : Set where
  m : M

idf : {A : Set} → A → A
idf x = x

k : _
k = idf

use : N
use = k {N} m
