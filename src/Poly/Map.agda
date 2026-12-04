{-# OPTIONS --type-in-type #-}
module Poly.Map where

--------------------------------------------------------------------------------

open import Function using (_∘_)
open import Poly.Core

--------------------------------------------------------------------------------

-- | A map between two Polynomials
infixr 0 _⇒_
record _⇒_ (P Q : Poly) : Set where
  no-eta-equality
  field
    map-base : P .Base → Q .Base 
    map-fiber : (tag : P .Base ) → Q .Fiber (map-base tag) → P .Fiber tag

open _⇒_ public

idₚ : ∀{P : Poly} → P ⇒ P
idₚ .map-base tag = tag
idₚ .map-fiber tag args = args

infixr 4 _∘ₚ_
_∘ₚ_ : ∀{P Q R : Poly} → Q ⇒ R → P ⇒ Q → P ⇒ R
(q⇒r ∘ₚ p⇒q) .map-base = q⇒r .map-base ∘ p⇒q .map-base
(q⇒r ∘ₚ p⇒q) .map-fiber ptag rargs = p⇒q .map-fiber ptag (map-fiber q⇒r (map-base p⇒q ptag) rargs)

infixr 4 _⨟ₚ_
_⨟ₚ_ : ∀{P Q R : Poly} → P ⇒ Q → Q ⇒ R → P ⇒ R
(p⇒q ⨟ₚ q⇒r) .map-base = q⇒r .map-base ∘ p⇒q .map-base
(p⇒q ⨟ₚ q⇒r) .map-fiber ptag rargs = p⇒q .map-fiber ptag (map-fiber q⇒r (map-base p⇒q ptag) rargs)
