\begin{code}
{-# OPTIONS --safe --without-K #-}
open import UF.Univalence
module SharingWarm (ua : Univalence) where
open import UF.Subsingletons
open import UF.Equiv hiding (_≅_)
open import UF.UA-FunExt
open import UF.FunExt
private
 fe : FunExt
 fe = Univalence-gives-FunExt ua
open import MLTT.Spartan
open import Ordinals.Arithmetic fe
open import Ordinals.Equivalence
open import Ordinals.Notions
open import Ordinals.OrdinalOfOrdinals ua
open import Ordinals.Type
import Ordinals.OrdinalOfOrdinals as O
\end{code}
