-- | Monoidal structures on the category Poly
module Poly.Category.Monoidal where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly
open import Poly.Map.Iso
open import Poly.Category.Bifunctor using (Bifunctor)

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

record MonoidalStructure (_⊙_ : Poly → Poly → Poly) (Unit : Poly) : Type₁ where
  no-eta-equality

  field
    bifunctor : Bifunctor _⊙_
    unitor-l : ∀{P : Poly} → Unit ⊙ P ≅ₚ P
    unitor-r : ∀{P : Poly} → P ⊙ Unit ≅ₚ P
    associator : ∀{P Q R : Poly} → P ⊙ (Q ⊙ R) ≅ₚ (P ⊙ Q) ⊙ R

  open Bifunctor bifunctor
  field
    unitor-l-natural
      : ∀{P Q : Poly}
      → (f : P ⇒ Q)
      → unitor-l .fwd ⨟ₚ f ≡ second f ⨟ₚ unitor-l .fwd

    unitor-r-natural
      : ∀{P Q : Poly}
      → (f : P ⇒ Q)
      → unitor-r .fwd ⨟ₚ f ≡ first f ⨟ₚ unitor-r .fwd

    associator-natural
      : ∀{P P' Q Q' R R' : Poly}
      → (f : P ⇒ P')
      → (g : Q ⇒ Q')
      → (h : R ⇒ R')
      → bimap f (bimap g h) ⨟ₚ associator .fwd ≡ associator .fwd ⨟ₚ bimap (bimap f g) h

    triangle
      : ∀{P Q : Poly}
      → second {R = P} (unitor-l {P = Q} .fwd) ≡ associator .fwd ⨟ₚ first (unitor-r .fwd)

    pentagon
      : ∀{P Q R S : Poly}
      → associator {P = P} {Q = Q} {R = R ⊙ S} .fwd ⨟ₚ associator .fwd ≡ second (associator .fwd) ⨟ₚ associator .fwd ⨟ₚ first (associator .fwd)
