-- A non-terminating function next to a hole in a type: agda reports the
-- termination problem; filling the hole must not make the load look clean.
module LoopBesideTypeHole where

postulate A : {!!}

f : Set → Set
f x = f x
