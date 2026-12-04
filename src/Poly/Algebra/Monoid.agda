{-# OPTIONS --type-in-type #-}
-- | Monoids on Poly
module Poly.Algebra.Monoid where

--------------------------------------------------------------------------------

open import Poly

--------------------------------------------------------------------------------

-- | A monoid structure in Poly with no laws provided
record ProposedMonoid (_⊙_ : Poly → Poly → Poly) (I : Poly) : Set where
  field
    P : Poly
    ε : I ⇒ P 
    _⋆_ : P ⊙ P ⇒ P

open ProposedMonoid public
