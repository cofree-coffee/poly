module Poly.Monoidal.Coproduct where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly.Prelude
open import Poly.Category.Bifunctor
open import Poly
open import Poly.Functor
open import Poly.Algebra.Comonoid
open import Poly.Algebra.Monoid
open import Poly.Map.Iso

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

bifunctor-+ : Bifunctor (_+_)
bifunctor-+ .bimap p⇒q r⇒z .map-base (inl p-base) = inl (p⇒q .map-base p-base)
bifunctor-+ .bimap p⇒q r⇒z .map-base (inr r-base) = inr (r⇒z .map-base r-base)
bifunctor-+ .bimap p⇒q r⇒z .map-fiber (inl p-base) q-fib = p⇒q .map-fiber p-base q-fib
bifunctor-+ .bimap p⇒q r⇒z .map-fiber (inr r-base) z-fib = r⇒z .map-fiber r-base z-fib
bifunctor-+ .identity =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (λ q-base → refl)))
    (funextP (⊎-elim (λ p-base → refl) (λ q-base → refl)))
bifunctor-+ .composition =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) λ q-base → refl))
    (funextP (⊎-elim (λ p-base → refl) (λ q-base → refl)))

open Bifunctor bifunctor-+ public
  hiding (identity; composition)
  renaming (bimap to infixr 45 _+⇒_; first to +-first; second to +-second)

open Bifunctor bifunctor-+ public
  using ()
  renaming (bimap to +-bimap)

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

module _ {P : Poly} where
  +-unital-r-fwd : P + 𝟘 ⇒ P
  +-unital-r-fwd .map-base (inl p-base) = p-base
  +-unital-r-fwd .map-fiber (inl p-base) p-fib = p-fib

  +-unital-r-bwd : P ⇒ P + 𝟘
  +-unital-r-bwd .map-base p-base = inl p-base
  +-unital-r-bwd .map-fiber p-base p-fib = p-fib

  +-unital-r-base :
    (x : P .Base ⊎ ⊥)
    → inl (+-unital-r-fwd .map-base x) ≡ x
  +-unital-r-base (inl p-base) = refl

  +-unital-r-fiber :
    (base : P .Base ⊎ ⊥) →
    PathP (λ i → (P + 𝟘) .Fiber (+-unital-r-base base i) → (P + 𝟘) .Fiber base) (λ r-fib → +-unital-r-fwd .map-fiber base r-fib) (λ fiber → fiber)
  +-unital-r-fiber (inl p-base) = refl

  +-unital-r : P + 𝟘 ≅ₚ P
  fwd +-unital-r = +-unital-r-fwd
  bwd +-unital-r = +-unital-r-bwd
  fwd-bwd (+-unital-r) = ⇒-path (funext +-unital-r-base) (funextP +-unital-r-fiber)
  bwd-fwd +-unital-r = ⇒-path refl refl

module _ {P : Poly} where
  +-unital-l-fwd : 𝟘 + P ⇒ P
  +-unital-l-fwd .map-base (inr p-base) = p-base
  +-unital-l-fwd .map-fiber (inr p-base) p-fib = p-fib

  +-unital-l-bwd : P ⇒ 𝟘 + P
  +-unital-l-bwd .map-base p-base = inr p-base
  +-unital-l-bwd .map-fiber p-base p-fib = p-fib

  +-unital-l-base :
    (x : ⊥ ⊎ P .Base)
    → inr (+-unital-l-fwd .map-base x) ≡ x
  +-unital-l-base (inr p-base) = refl

  +-unital-l-fiber :
    (base : ⊥ ⊎ P .Base) →
    PathP (λ i → (𝟘 + P) .Fiber (+-unital-l-base base i) → (𝟘 + P) .Fiber base) (λ r-fib → +-unital-l-fwd .map-fiber base r-fib) (λ fiber → fiber)
  +-unital-l-fiber (inr p-base) = refl

  +-unital-l : (𝟘 + P) ≅ₚ P
  fwd +-unital-l = +-unital-l-fwd
  bwd +-unital-l = +-unital-l-bwd
  fwd-bwd +-unital-l  = ⇒-path (funext +-unital-l-base) (funextP +-unital-l-fiber)
  bwd-fwd +-unital-l = ⇒-path refl refl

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

-- | The functor of a coproduct of polynomials is the coproduct of their functors, as a path.
⟦⟧-+-path : ∀{P Q : Poly} → ⟦ P + Q ⟧ ≡ λ X → (⟦ P ⟧ X ⊎ ⟦ Q ⟧ X)
⟦⟧-+-path = funext λ X → ua ⟦⟧-+
