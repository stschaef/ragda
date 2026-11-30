The equation TypeTopology's Ordinals.BuraliForti hangs on (its
`d = eqtoidₒ … c`), cut down: `OO`/`_↓_` on the left are the
module-application copies of `open import Ordinals.OrdinalOfOrdinals ua`.

\begin{code}
{-# OPTIONS --safe --without-K #-}
open import UF.Univalence
module AccOrdinalLowerset (ua : Univalence) where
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

T2b : (α : Ordinal 𝓤) → (OO 𝓤 ↓ α) ＝ (O._↓_ ua (O.OO ua 𝓤) α)
T2b α = refl
\end{code}
