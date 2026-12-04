{-# OPTIONS --type-in-type #-}
module Poly.Monoidal.These where

--------------------------------------------------------------------------------

open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (id)
open import Poly
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product


--------------------------------------------------------------------------------

-- | P ∨ Q
--
-- P ∨ Q ≔ P + (P ⊗ Q) + Q
infixr 5 _∨_
_∨_ :  Poly → Poly → Poly
P ∨ Q = P + (P ×ₚ Q) + Q

-- _∨⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ∨ R ⇒ Q ∨ Z
-- (p⇒q ∨⇒ r⇒z) .map-base (inj₁ p-base) = inj₁ (map-base p⇒q p-base)
-- (p⇒q ∨⇒ r⇒z) .map-base (inj₂ (inj₁ (p-base , r-base))) = inj₂ (inj₁ ((map-base p⇒q p-base) , (map-base r⇒z r-base)))
-- (p⇒q ∨⇒ r⇒z) .map-base (inj₂ (inj₂ r-base)) = inj₂ (inj₂ (map-base r⇒z r-base))
-- (p⇒q ∨⇒ r⇒z) .map-fiber (inj₁ p-base) fiber = map-fiber p⇒q p-base fiber
-- (p⇒q ∨⇒ r⇒z) .map-fiber (inj₂ (inj₁ (p-base , r-base))) (q-fib , z-fib) = (map-fiber p⇒q p-base q-fib) , map-fiber r⇒z r-base z-fib
-- (p⇒q ∨⇒ r⇒z) .map-fiber (inj₂ (inj₂ r-base)) fiber = map-fiber r⇒z r-base fiber

-- | _∨_ This Inclusion
This : ∀{P Q : Poly} → P ⇒ (P ∨ Q)
This .map-base p-base = inj₁ p-base
This .map-fiber p-base = id

-- | _∨_ That Inclusion
That : ∀{P Q : Poly} → Q ⇒ (P ∨ Q)
That .map-base q-base = inj₂ (inj₂ q-base)
That .map-fiber q-base = id

-- | _∨_ These Inclusion
These : ∀{P Q : Poly} → (P ×ₚ Q) ⇒ (P ∨ Q)
These .map-base bases = inj₂ (inj₁ bases)
These .map-fiber bases = id

-- | _∨_ Eliminator
theseₚ : ∀{P Q R : Poly} → P ⇒ R → Q ⇒ R → (P ×ₚ Q) ⇒ R → (P ∨ Q) ⇒ R
(theseₚ p⇒r q⇒r pq⇒r) .map-base  (inj₁ p-base) = map-base p⇒r p-base
(theseₚ p⇒r q⇒r pq⇒r) .map-base (inj₂ (inj₁ bases)) = map-base pq⇒r bases
(theseₚ p⇒r q⇒r pq⇒r) .map-base (inj₂ (inj₂ q-base)) = map-base q⇒r q-base
(theseₚ p⇒r q⇒r pq⇒r) .map-fiber (inj₁ p-base) fiber = map-fiber p⇒r p-base fiber
(theseₚ p⇒r q⇒r pq⇒r) .map-fiber (inj₂ (inj₁ bases)) fiber = map-fiber pq⇒r bases fiber
(theseₚ p⇒r q⇒r pq⇒r) .map-fiber (inj₂ (inj₂ q-base)) fiber = map-fiber q⇒r q-base fiber
--theseₚ p⇒r q⇒r pq⇒r = {!!}

--------------------------------------------------------------------------------

-- | P Ⓥ Q
--
-- Σ[ (i , j) ∈ P .Base × Q . Base] x^(aᵢ Ⓥ bⱼ)
infixr 8 _Ⓥ_
_Ⓥ_ : Poly → Poly → Poly
(P Ⓥ Q) .Base = P .Base × Q .Base
(P Ⓥ Q) .Fiber = λ where
  (p-base , q-base) →  Fiber P p-base ⊎ (Fiber P p-base × Fiber Q q-base) ⊎ Fiber Q q-base

_Ⓥ⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P Ⓥ  R ⇒ Q Ⓥ Z
(p⇒q Ⓥ⇒ r⇒z) .map-base (p-base , r-base) = map-base p⇒q p-base , map-base r⇒z r-base
(p⇒q Ⓥ⇒ r⇒z) .map-fiber (p-base , r-base) (inj₁ q-fib) = inj₁ (map-fiber p⇒q p-base q-fib)
(p⇒q Ⓥ⇒ r⇒z) .map-fiber (p-base , r-base) (inj₂ (inj₁ (q-fib , z-fib))) = inj₂ (inj₁ ((map-fiber p⇒q p-base q-fib) , (map-fiber r⇒z r-base z-fib)))
(p⇒q Ⓥ⇒ r⇒z) .map-fiber (p-base , r-base) (inj₂ (inj₂ z-fib)) = inj₂ (inj₂ (map-fiber r⇒z r-base z-fib))

--------------------------------------------------------------------------------

-- | P ⊘ Q
--
-- P ⊘ Q ≔ P + (P ×ₚ Q) + Q
infixr 4 _⊘_
_⊘_ : Poly → Poly → Poly
P ⊘ Q = P + (P ×ₚ Q) + Q

--------------------------------------------------------------------------------

-- | P ⊛ Q
--
-- P ⊛ Q ≔  P + (P Ⓥ Q) + Q
infixr 4 _⊛_
_⊛_ : Poly → Poly → Poly
P ⊛ Q = P + (P Ⓥ Q) + Q
