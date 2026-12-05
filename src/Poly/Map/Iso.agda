-- | Isomorphisms in Poly
module Poly.Map.Iso where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly

--------------------------------------------------------------------------------

-- | An Isomorphism in Poly with no laws provided
record ProposedIso (P Q : Poly) : Type where
  field
    fwd : P ⇒ Q
    bwd : Q ⇒ P

open ProposedIso public
