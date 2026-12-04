{-# OPTIONS --type-in-type #-}
module Poly.Wiring.Diagram where

--------------------------------------------------------------------------------

open import Poly

--------------------------------------------------------------------------------

-- | A wiring diagram is a poly map 'P ⇒ Q' where 'Q' is the outer
-- interface of the diagram and 'P' describes the interior mappings of
-- the diagram.
Diagram : Poly → Poly → Set
Diagram P Q = P ⇒ Q
