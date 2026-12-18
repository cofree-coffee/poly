-- | Monoidal structures on the category Poly
module Poly.Category.Monoidal where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly
open import Poly.Map.Iso
open import Poly.Category.Bifunctor

--------------------------------------------------------------------------------
-- To implement
--
-- A record for a monoidal structure on Poly. Its parameters are the
-- product, of type Poly → Poly → Poly, and the unit, a Poly.
--
-- Data:
--
-- * A bifunctor structure for the product, from Poly.Category.Bifunctor.
--
-- * The left unitor. For each P, the product of the unit with P is
--   isomorphic to P.
--
-- * The right unitor. For each P, the product of P with the unit is
--   isomorphic to P.
--
-- * The associator. For each P, Q, and R, the two ways to put
--   parentheses in a product of three are isomorphic.
--
-- Each of the three is an isomorphism '≅ₚ'. Fix one direction for 'fwd'
-- and use it for all products. Today '⊗-unit-l' and '◁-unit-l' point in
-- opposite directions.
--
-- Laws, which can come after the first users of the record:
--
-- * Naturality. Each unitor and the associator commute with bimap.
--
-- * Triangle. To remove a unit in the middle of a product of three
--   gives the same lens from the left and from the right, up to the
--   associator.
--
-- * Pentagon. The two ways to move parentheses in a product of four,
--   from all on one side to all on the other side, are the same lens.
--
-- Instances, each in the module of its product:
--
-- * '_⊗_' with unit '𝕐' in Poly.Monoidal.Tensor. All of its maps exist.
--
-- * '_◁_' with unit '𝕐' in Poly.Monoidal.Compose. The unitors exist.
--   The associator exists as two lenses, '◁-assocₗ' and '◁-assocᵣ'. It
--   needs the two round-trip proofs to become one '≅ₚ'.
--
-- * '_×ₚ_' in Poly.Monoidal.Product and '_+_' in Poly.Monoidal.Coproduct.
--   Neither has a unitor or an associator yet.
