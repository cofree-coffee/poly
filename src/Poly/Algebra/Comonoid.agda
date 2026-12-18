-- | Comonoids on Poly
module Poly.Algebra.Comonoid where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly

--------------------------------------------------------------------------------
-- To implement
--
-- A record for a comonoid in a monoidal structure on Poly. Its
-- parameters are a monoidal structure, from Poly.Category.Monoidal, and
-- the polynomial P that carries the comonoid.
--
-- It is 'Comonoid-◁' from Poly.Monoidal.Compose, with each thing that
-- belongs to '_◁_' replaced by a field of the monoidal structure.
--
-- Data:
--
-- * counit. A lens from P to the unit.
--
-- * comultiply. A lens from P to the product of P with P.
--
-- Laws:
--
-- * Left counit. comultiply, then counit on the left side, is the left
--   unitor.
--
-- * Right counit. comultiply, then counit on the right side, is the
--   right unitor.
--
-- * Coassociativity. comultiply, then comultiply on the left side, is
--   comultiply, then comultiply on the right side, up to the associator.
--
-- After it exists:
--
-- * 'Comonoid-◁' becomes this record at '_◁_', and 'store-comonoid' in
--   Poly.Data.Store moves to it.
--
-- * 'ProposedComonoid' below has one user left, '×-monoid' in
--   Poly.Monoidal.Product.
--
-- * Poly.Algebra.Monoid can get the dual record in the same way.

--------------------------------------------------------------------------------

record ProposedComonoid (_⊙_ : Poly → Poly → Poly) (I : Poly) : Type₁ where
  constructor proposedComonoid
  field
    P : Poly
    e : P ⇒ I
    _⋆_ : P ⇒ P ⊙ P

-- comonoid-pow : ∀{P : Poly} → (n : ℕ) → (ProposedComonoid P) → P ⇒ pow-◁ n P
-- comonoid-pow {P} zero comonoid = ProposedComonoid.e comonoid
-- comonoid-pow {P} (suc zero) comonoid = ◁-id-intro P
-- comonoid-pow {P} (suc (suc n)) comonoid = (comonoid-pow (suc n) comonoid) ⨟ₚ {!!}
