-- Primitive.hs:958 maps PrimFloatACosh to doubleCosh, but the default fast
-- reducer (Reduce/Fast.hs) computes acosh, so agda rejects cosh 2 here.
-- Accepted by a literal transcription of Primitive.hs.
module RejACoshAsPrimitiveHs where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.String

r : primShowFloat (primFloatACosh 2.0) ≡ "3.7621956910836314"
r = refl
