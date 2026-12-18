module Poly.Monoidal.Coproduct where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Algebra.Monoid
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Prelude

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

--------------------------------------------------------------------------------
-- Functorial action

infixr 45 _+⇒_
_+⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P + R ⇒ Q + Z
(p⇒q +⇒ r⇒z) .map-base (inl p-base) = inl (p⇒q .map-base p-base)
(p⇒q +⇒ r⇒z) .map-base (inr r-base) = inr (r⇒z .map-base r-base)
(p⇒q +⇒ r⇒z) .map-fiber (inl p-base) q-fib = p⇒q .map-fiber p-base q-fib
(p⇒q +⇒ r⇒z) .map-fiber (inr r-base) z-fib = r⇒z .map-fiber r-base z-fib

+-bimap : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P + R ⇒ Q + Z
+-bimap = _+⇒_

+-first : ∀{P Q R : Poly} → P ⇒ Q → P + R ⇒ Q + R
+-first f = f +⇒ idₚ

+-second : ∀{P Q R : Poly} → P ⇒ Q → R + P ⇒ R + Q
+-second f = idₚ +⇒ f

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

--------------------------------------------------------------------------------
-- Monoids

+-monoid : ∀{P : Poly} → ProposedMonoid (_+_) 𝟘
ProposedMonoid.P (+-monoid {P}) = P
map-base (ε (+-monoid {P})) ()
map-fiber (ε (+-monoid {P})) () _
map-base (_⋆_ (+-monoid {P})) (inl p-base) = p-base
map-base (_⋆_ (+-monoid {P})) (inr p-base) = p-base
map-fiber (_⋆_ (+-monoid {P})) (inl p-base) p-fib = p-fib
map-fiber (_⋆_ (+-monoid {P})) (inr p-base) p-fib = p-fib

--------------------------------------------------------------------------------
-- Unitors

module _ {P : Poly} where
  +-unital-r-fwd : P + 𝟘 ⇒ P
  +-unital-r-fwd .map-base (inl p-base) = p-base
  +-unital-r-fwd .map-fiber (inl p-base) p-fib = p-fib

  +-unital-r-bwd : P ⇒ P + 𝟘
  +-unital-r-bwd .map-base p-base = inl p-base
  +-unital-r-bwd .map-fiber p-base p-fib = p-fib

module _ {P : Poly} where
  +-unital-l-fwd : 𝟘 + P ⇒ P
  +-unital-l-fwd .map-base (inr p-base) = p-base
  +-unital-l-fwd .map-fiber (inr p-base) p-fib = p-fib

  +-unital-l-bwd : P ⇒ 𝟘 + P
  +-unital-l-bwd .map-base p-base = inr p-base
  +-unital-l-bwd .map-fiber p-base p-fib = p-fib

--------------------------------------------------------------------------------
-- Injections and copairing

-- | Co-Product Left Inclusion
leftₚ : ∀{P Q : Poly} → P ⇒ (P + Q)
leftₚ = +-unital-r-bwd ⨟ₚ idₚ +⇒ +-monoid .ε

-- | Co-Product Right Inclusion
rightₚ : ∀{P Q : Poly} → Q ⇒ (P + Q)
rightₚ = +-unital-l-bwd ⨟ₚ +-monoid .ε +⇒ idₚ

-- | Co-Product eliminator
eitherₚ : ∀{P Q R : Poly} → P ⇒ R → Q ⇒ R → (P + Q) ⇒ R
eitherₚ p⇒r q⇒r .map-base (inl p-base) = p⇒r .map-base p-base
eitherₚ p⇒r q⇒r .map-base (inr q-base) = q⇒r .map-base q-base
eitherₚ p⇒r q⇒r .map-fiber (inl base) = p⇒r .map-fiber base
eitherₚ p⇒r q⇒r .map-fiber (inr base) = q⇒r .map-fiber base

+-split-l : ∀{P : Poly} → P ⇒ P + P
map-base +-split-l p-base = inl p-base
map-fiber +-split-l p-base p-fib = p-fib

+-split-r : ∀{P : Poly} → P ⇒ P + P
map-base +-split-r p-base = inr p-base
map-fiber +-split-r p-base p-fib = p-fib

--------------------------------------------------------------------------------
-- Extension

-- | The functor of a coproduct of polynomials is the coproduct of their functors.
⟦⟧-+ : ∀{P Q : Poly} {X : Type} → ⟦ P + Q ⟧ X ≃ (⟦ P ⟧ X ⊎ ⟦ Q ⟧ X)
⟦⟧-+ .fst (inl p-base , p-fib) = inl (p-base , p-fib)
⟦⟧-+ .fst (inr q-base , q-fib) = inr (q-base , q-fib)
⟦⟧-+ .snd =
  is-iso→is-equiv
    (iso
      (λ { (inl (p-base , p-fib)) → (inl p-base) , p-fib
         ; (inr (q-base , q-fib)) → (inr q-base) , q-fib })
      (λ { (inl x) → refl ; (inr x) → refl })
      λ { (inl x , p-fib) → refl ; (inr x , q-fib) → refl })
