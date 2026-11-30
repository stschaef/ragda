module RejDepApp where

open import Common

app : F Bool T → T true
app f = f false
