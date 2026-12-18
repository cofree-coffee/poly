-- | Other Monoidal Structures on Poly
module Poly.Monoidal.Lifted where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly

--------------------------------------------------------------------------------
-- For any symmetric monoidal product (I , _∙_) on Set, there is a corresponding
-- symmetric monoidal structure (y^I , ⊙) on Poly, where the monoidal product
-- given as:
--
--    Σ[ (p, q) ∈ P .Base × Q .Base ] (P .Fiber q) ∙ (Q .Fiber q)
--
-- TODO: Demand an actual monoid on set:
_⊙_ : (Type → Type → Type) → Poly → Poly → Poly
((_∙_ ⊙ P) Q) .Base = P .Base × Q .Base
((_∙_ ⊙ P) Q) .Fiber (p-base , q-base) = P .Fiber  p-base ∙ Q .Fiber  q-base
