module Poly.Wiring.Diagram where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly

--------------------------------------------------------------------------------

-- | A wiring diagram is a poly map 'P ⇒ Q' where 'Q' is the outer
-- interface of the diagram and 'P' describes the interior mappings of
-- the diagram.
Diagram : Poly → Poly → Type
Diagram P Q = P ⇒ Q
