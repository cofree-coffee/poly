-- | Isomorphisms in Poly
module Poly.Map.Iso.Base where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly

--------------------------------------------------------------------------------

infix 10 _≅ₚ_
record _≅ₚ_ (P Q : Poly) : Type where
  field
    fwd : P ⇒ Q
    bwd : Q ⇒ P
    fwd-bwd : fwd ⨟ₚ bwd ≡ idₚ
    bwd-fwd : bwd ⨟ₚ fwd ≡ idₚ

open _≅ₚ_ public
