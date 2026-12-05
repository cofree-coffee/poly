module Poly.Monoidal.Coproduct where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Functor
open import Poly.Algebra.Comonoid
open import Poly.Algebra.Monoid
open import Poly.Map.Iso
open import Poly.Functor.Set

open ProposedIso
open _≃₁_

--------------------------------------------------------------------------------

-- | P + Q
-- The Categorical Co-Product of two Polyonomials
--
-- P + Q ≔ ∑[ j ∈ I ] x^aᵢ + ∑[ j ∈ J ] y^bⱼ
infixr 23 _+_
_+_ : Poly → Poly → Poly
(P + Q) .Base = P .Base ⊎ Q .Base
(P + Q) .Fiber (inl x) = P .Fiber x
(P + Q) .Fiber (inr y) = Q .Fiber y

infixr 45 _+⇒_
_+⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P + R ⇒ Q + Z
(p⇒q +⇒ r⇒z) .map-base (inl p-base) = inl (map-base p⇒q p-base)
(p⇒q +⇒ r⇒z) .map-base (inr r-base) = inr (map-base r⇒z r-base)
(p⇒q +⇒ r⇒z) .map-fiber (inl p-base) = map-fiber p⇒q p-base
(p⇒q +⇒ r⇒z) .map-fiber (inr r-base) = map-fiber r⇒z r-base

+-split-l : ∀{P : Poly} → P ⇒ P + P
map-base +-split-l p-base = inl p-base
map-fiber +-split-l p-base p-fib = p-fib

+-split-r : ∀{P : Poly} → P ⇒ P + P
map-base +-split-r p-base = inr p-base
map-fiber +-split-r p-base p-fib = p-fib

+-monoid : ∀{P : Poly} → ProposedMonoid (_+_) 𝟘
ProposedMonoid.P (+-monoid {P}) = P
map-base (ε (+-monoid {P})) ()
map-fiber (ε (+-monoid {P})) () _
map-base (_⋆_ (+-monoid {P})) (inl p-base) = p-base
map-base (_⋆_ (+-monoid {P})) (inr p-base) = p-base
map-fiber (_⋆_ (+-monoid {P})) (inl p-base) p-fib = p-fib
map-fiber (_⋆_ (+-monoid {P})) (inr p-base) p-fib = p-fib

+-unital-r : ∀{P : Poly} → ProposedIso (P + 𝟘) P
map-base (fwd +-unital-r) (inl p-base) = p-base
map-fiber (fwd +-unital-r) (inl p-base) p-fib = p-fib
map-base (bwd +-unital-r) p-base = inl p-base
map-fiber (bwd +-unital-r) p-base p-fib = p-fib

+-unital-l : ∀{P : Poly} → ProposedIso (𝟘 + P) P
map-base (fwd +-unital-l) (inr p-base) = p-base
map-fiber (fwd +-unital-l) (inr p-base) p-fib = p-fib
map-base (bwd +-unital-l) p-base = inr p-base
map-fiber (bwd +-unital-l) p-base p-fib = p-fib

-- | Co-Product Left Inclusion
leftₚ : ∀{P Q : Poly} → P ⇒ (P + Q) 
leftₚ = +-unital-r .bwd ⨟ₚ idₚ +⇒ +-monoid .ε

-- | Co-Product Right Inclusion
rightₚ : ∀{P Q : Poly} → Q ⇒ (P + Q)
rightₚ = +-unital-l .bwd ⨟ₚ +-monoid .ε +⇒ idₚ

-- | Co-Product eliminator
eitherₚ : ∀{P Q R : Poly} → P ⇒ R → Q ⇒ R → (P + Q) ⇒ R
eitherₚ p⇒r q⇒r .map-base (inl p-base) = p⇒r .map-base p-base
eitherₚ p⇒r q⇒r .map-base (inr q-base) = q⇒r .map-base q-base
eitherₚ p⇒r q⇒r .map-fiber (inl base) = p⇒r .map-fiber base
eitherₚ p⇒r q⇒r .map-fiber (inr base) = q⇒r .map-fiber base

+-left : ∀{P Q R : Poly} → P ⇒ Q → (P + R) ⇒ (Q + R)
+-left p⇒q .map-base (inl p-base) = inl (map-base p⇒q p-base)
+-left p⇒q .map-base (inr r-base) = inr r-base
+-left p⇒q .map-fiber (inl p-base) fiber = map-fiber p⇒q p-base fiber
+-left p⇒q .map-fiber (inr r-base) fiber = fiber

right : ∀{P Q R : Poly} → P ⇒ Q → (R + P) ⇒ (R + Q)
right p⇒q .map-base (inl r-base) = inl r-base
right p⇒q .map-base (inr p-base) = inr (map-base p⇒q p-base)
right p⇒q .map-fiber (inl r-base) fiber = fiber
right p⇒q .map-fiber (inr p-base) fiber = map-fiber p⇒q p-base fiber

⟦⟧-+ : ∀{P Q : Poly} → ⟦ P + Q ⟧ ≃₁ ⟦ P ⟧ +₁ ⟦ Q ⟧
⟦⟧-+ .to (inl p-base , x) = inl (p-base , x)
⟦⟧-+ .to (inr q-base , y) = inr (q-base , y)
⟦⟧-+ .from (inl (p-base , x)) = inl p-base , x
⟦⟧-+ .from (inr (q-base , y)) = inr q-base , y
