-- typeInCurrent's wakeIrrelevantVars: Cmd_infer may mention an irrelevant
-- variable; a give may not (the give is refused with agda's error, or this
-- port refuses).
module GiveIrrelevantRej where

f : (A : Set) (g : .A → A) .(a : A) → A
f A g a = {!!}

h : (A : Set) .(a : A) → A
h A a = {!!}
