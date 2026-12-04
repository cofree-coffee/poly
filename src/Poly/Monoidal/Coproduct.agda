{-# OPTIONS --type-in-type #-}
module Poly.Monoidal.Coproduct where

--------------------------------------------------------------------------------

open import Data.Product using (_,_; ∃-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit
open import Poly
open import Poly.Functor
open import Poly.Algebra.Comonoid
open import Poly.Algebra.Monoid
open import Poly.Map.Iso
open import Poly.Functor.Set

open ProposedIso
open _≃_

--------------------------------------------------------------------------------

-- | P + Q
-- The Categorical Co-Product of two Polyonomials
--
-- P + Q ≔ ∑[ j ∈ I ] x^aᵢ + ∑[ j ∈ J ] y^bⱼ
infixr 6 _+_
_+_ : Poly → Poly → Poly
(P + Q) .Base = P .Base ⊎ Q .Base
(P + Q) .Fiber (inj₁ x) = P .Fiber x
(P + Q) .Fiber (inj₂ y) = Q .Fiber y

_+⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P + R ⇒ Q + Z
(p⇒q +⇒ r⇒z) .map-base (inj₁ p-base) = inj₁ (map-base p⇒q p-base)
(p⇒q +⇒ r⇒z) .map-base (inj₂ r-base) = inj₂ (map-base r⇒z r-base)
(p⇒q +⇒ r⇒z) .map-fiber (inj₁ p-base) = map-fiber p⇒q p-base
(p⇒q +⇒ r⇒z) .map-fiber (inj₂ r-base) = map-fiber r⇒z r-base

+-split-l : ∀{P : Poly} → P ⇒ P + P
map-base +-split-l p-base = inj₁ p-base
map-fiber +-split-l p-base p-fib = p-fib

+-split-r : ∀{P : Poly} → P ⇒ P + P
map-base +-split-r p-base = inj₂ p-base
map-fiber +-split-r p-base p-fib = p-fib

+-monoid : ∀{P : Poly} → ProposedMonoid (_+_) 𝟘
ProposedMonoid.P (+-monoid {P}) = P
map-base (ε (+-monoid {P})) ()
map-fiber (ε (+-monoid {P})) () _
map-base (_⋆_ (+-monoid {P})) (inj₁ p-base) = p-base
map-base (_⋆_ (+-monoid {P})) (inj₂ p-base) = p-base
map-fiber (_⋆_ (+-monoid {P})) (inj₁ p-base) p-fib = p-fib
map-fiber (_⋆_ (+-monoid {P})) (inj₂ p-base) p-fib = p-fib

+-unital-r : ∀{P : Poly} → ProposedIso (P + 𝟘) P
map-base (fwd +-unital-r) (inj₁ p-base) = p-base
map-fiber (fwd +-unital-r) (inj₁ p-base) p-fib = p-fib
map-base (bwd +-unital-r) p-base = inj₁ p-base
map-fiber (bwd +-unital-r) p-base p-fib = p-fib

+-unital-l : ∀{P : Poly} → ProposedIso (𝟘 + P) P
map-base (fwd +-unital-l) (inj₂ p-base) = p-base
map-fiber (fwd +-unital-l) (inj₂ p-base) p-fib = p-fib
map-base (bwd +-unital-l) p-base = inj₂ p-base
map-fiber (bwd +-unital-l) p-base p-fib = p-fib

-- | Co-Product Left Inclusion
leftₚ : ∀{P Q : Poly} → P ⇒ (P + Q) 
leftₚ = +-unital-r .bwd ⨟ₚ idₚ +⇒ +-monoid .ε

-- | Co-Product Right Inclusion
rightₚ : ∀{P Q : Poly} → Q ⇒ (P + Q)
rightₚ = +-unital-l .bwd ⨟ₚ +-monoid .ε +⇒ idₚ

-- | Co-Product eliminator
eitherₚ : ∀{P Q R : Poly} → P ⇒ R → Q ⇒ R → (P + Q) ⇒ R
eitherₚ p⇒r q⇒r .map-base (inj₁ p-base) = p⇒r .map-base p-base
eitherₚ p⇒r q⇒r .map-base (inj₂ q-base) = q⇒r .map-base q-base
eitherₚ p⇒r q⇒r .map-fiber (inj₁ base) = p⇒r .map-fiber base
eitherₚ p⇒r q⇒r .map-fiber (inj₂ base) = q⇒r .map-fiber base

+-left : ∀{P Q R : Poly} → P ⇒ Q → (P + R) ⇒ (Q + R)
+-left p⇒q .map-base (inj₁ p-base) = inj₁ (map-base p⇒q p-base)
+-left p⇒q .map-base (inj₂ r-base) = inj₂ r-base
+-left p⇒q .map-fiber (inj₁ p-base) fiber = map-fiber p⇒q p-base fiber
+-left p⇒q .map-fiber (inj₂ r-base) fiber = fiber

right : ∀{P Q R : Poly} → P ⇒ Q → (R + P) ⇒ (R + Q)
right p⇒q .map-base (inj₁ r-base) = inj₁ r-base
right p⇒q .map-base (inj₂ p-base) = inj₂ (map-base p⇒q p-base)
right p⇒q .map-fiber (inj₁ r-base) fiber = fiber
right p⇒q .map-fiber (inj₂ p-base) fiber = map-fiber p⇒q p-base fiber

⟦⟧-+ : ∀{P Q : Poly} → ⟦ P + Q ⟧ ≃ ⟦ P ⟧ +₁ ⟦ Q ⟧
⟦⟧-+ .to (inj₁ p-base , x) = inj₁ (p-base , x)
⟦⟧-+ .to (inj₂ q-base , y) = inj₂ (q-base , y)
⟦⟧-+ .from (inj₁ (p-base , x)) = inj₁ p-base , x
⟦⟧-+ .from (inj₂ (q-base , y)) = inj₂ q-base , y
