-- The seven `*Injective` primitives (mkPrimInjective, Primitive.hs:452):
-- declared at the type upstream builds, and computing to `refl t` when the
-- proof is a constructor.  stdlib Data.Char.Properties, Data.Word64.Properties
-- and Reflection.AST.Meta refused ("in scope but has no definition").
module AccPrimInjective where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Char
open import Agda.Builtin.Char.Properties
open import Agda.Builtin.Word
open import Agda.Builtin.Word.Properties
open import Agda.Builtin.String
open import Agda.Builtin.String.Properties
open import Agda.Builtin.Float
open import Agda.Builtin.Float.Properties
open import Agda.Builtin.Reflection
open import Agda.Builtin.Reflection.Properties

char′ : primCharToNatInjective 'a' 'a' refl ≡ refl
char′ = refl

word′ : primWord64ToNatInjective (primWord64FromNat 3) (primWord64FromNat 3) refl ≡ refl
word′ = refl

str″ : primStringToListInjective "ab" "ab" refl ≡ refl
str″ = refl

str′ : primStringFromListInjective ('a' ∷ []) ('a' ∷ []) refl ≡ refl
str′ = refl

flt : primFloatToWord64Injective 1.0 1.0 refl ≡ refl
flt = refl

qn′ : primQNameToWord64sInjective (quote Nat) (quote Nat) refl ≡ refl
qn′ = refl

-- Injectivity used as a lemma: a variable proof, stuck but well typed.
inj : (c d : Char) → primCharToNat c ≡ primCharToNat d → c ≡ d
inj = primCharToNatInjective

meta′ : (x y : Meta) → primMetaToNat x ≡ primMetaToNat y → x ≡ y
meta′ = primMetaToNatInjective
