module AccConeLibSafeClean where

open import Strict

twice : Unit -> Unit
twice x = id (id x)
