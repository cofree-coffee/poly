{-# OPTIONS --type-in-type #-}
-- | Other Monoidal Structures on Poly
module Poly.Monoidal.Lifted where

--------------------------------------------------------------------------------

open import Data.Product using (_×_; _,_)
open import Poly

--------------------------------------------------------------------------------
-- For any symmetric monoidal product (I , _∙_) on Set, there is a corresponding
-- symmetric monoidal structure (y^I , ⊙) on Poly, where the monoidal product
-- given as:
--
--    Σ[ (p, q) ∈ P .Base × Q .Base ] (P .Fiber q) ∙ (Q .Fiber q)
--
-- TODO: Demand an actual monoid on set:
_⊙_ : (Set → Set → Set) → Poly → Poly → Poly
Base ((_∙_ ⊙ P) Q) = P .Base × Q .Base
Fiber ((_∙_ ⊙ P) Q) (p-base , q-base) = P .Fiber  p-base ∙ Q .Fiber  q-base
