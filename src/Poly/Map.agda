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
    map-fiber : (base : P .Base ) → Q .Fiber (map-base base) → P .Fiber base

open _⇒_ public

idₚ : ∀{P : Poly} → P ⇒ P
idₚ .map-base base = base
idₚ .map-fiber base fiber = fiber

infixr 4 _∘ₚ_
_∘ₚ_ : ∀{P Q R : Poly} → Q ⇒ R → P ⇒ Q → P ⇒ R
(q⇒r ∘ₚ p⇒q) .map-base = q⇒r .map-base ∘ p⇒q .map-base
(q⇒r ∘ₚ p⇒q) .map-fiber p-base r-fib = p⇒q .map-fiber p-base (map-fiber q⇒r (map-base p⇒q p-base) r-fib)

infixr 4 _⨟ₚ_
_⨟ₚ_ : ∀{P Q R : Poly} → P ⇒ Q → Q ⇒ R → P ⇒ R
(p⇒q ⨟ₚ q⇒r) .map-base = q⇒r .map-base ∘ p⇒q .map-base
(p⇒q ⨟ₚ q⇒r) .map-fiber p-base r-fib = p⇒q .map-fiber p-base (map-fiber q⇒r (map-base p⇒q p-base) r-fib)
