module Poly.Monoidal.Coproduct.Base where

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

+-first : ∀{P Q R : Poly} → P ⇒ R → P + Q ⇒ R + Q
+-first f = f +⇒ idₚ

+-second : ∀{P Q R : Poly} → Q ⇒ R → P + Q ⇒ P + R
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
+-monoid {P} .ProposedMonoid.P = P
+-monoid {P} .ε .map-base ()
+-monoid {P} .ε .map-fiber () _
+-monoid {P} ._⋆_ .map-base (inl p-base) = p-base
+-monoid {P} ._⋆_ .map-base (inr p-base) = p-base
+-monoid {P} ._⋆_ .map-fiber (inl p-base) p-fib = p-fib
+-monoid {P} ._⋆_ .map-fiber (inr p-base) p-fib = p-fib

--------------------------------------------------------------------------------
-- Unitors and associator

+-unitor-l : ∀{P : Poly} → 𝟘 + P ≅ₚ P
+-unitor-l .fwd .map-base (inr p-base) = p-base
+-unitor-l .fwd .map-fiber (inr p-base) p-fib = p-fib
+-unitor-l .bwd .map-base p-base = inr p-base
+-unitor-l .bwd .map-fiber p-base p-fib = p-fib
+-unitor-l .fwd-bwd =
  ⇒-path
    (funext (⊎-elim (λ ()) (λ p-base → refl)))
    (funextP (⊎-elim (λ ()) (λ p-base → refl)))
+-unitor-l .bwd-fwd = ⇒-path refl refl

+-unitor-r : ∀{P : Poly} → P + 𝟘 ≅ₚ P
+-unitor-r .fwd .map-base (inl p-base) = p-base
+-unitor-r .fwd .map-fiber (inl p-base) p-fib = p-fib
+-unitor-r .bwd .map-base p-base = inl p-base
+-unitor-r .bwd .map-fiber p-base p-fib = p-fib
+-unitor-r .fwd-bwd =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (λ ())))
    (funextP (⊎-elim (λ p-base → refl) (λ ())))
+-unitor-r .bwd-fwd = ⇒-path refl refl

+-assoc : ∀{P Q R : Poly} → P + (Q + R) ≅ₚ (P + Q) + R
+-assoc .fwd .map-base (inl p-base) = inl (inl p-base)
+-assoc .fwd .map-base (inr (inl q-base)) = inl (inr q-base)
+-assoc .fwd .map-base (inr (inr r-base)) = inr r-base
+-assoc .fwd .map-fiber (inl p-base) p-fib = p-fib
+-assoc .fwd .map-fiber (inr (inl q-base)) q-fib = q-fib
+-assoc .fwd .map-fiber (inr (inr r-base)) r-fib = r-fib
+-assoc .bwd .map-base (inl (inl p-base)) = inl p-base
+-assoc .bwd .map-base (inl (inr q-base)) = inr (inl q-base)
+-assoc .bwd .map-base (inr r-base) = inr (inr r-base)
+-assoc .bwd .map-fiber (inl (inl p-base)) p-fib = p-fib
+-assoc .bwd .map-fiber (inl (inr q-base)) q-fib = q-fib
+-assoc .bwd .map-fiber (inr r-base) r-fib = r-fib
+-assoc .fwd-bwd =
  ⇒-path
    (funext (⊎-elim (λ x → refl) (⊎-elim (λ x → refl) (λ y → refl))))
    (funextP (⊎-elim (λ x → refl) (⊎-elim (λ x → refl) λ y → refl)))
+-assoc .bwd-fwd =
  ⇒-path
    (funext (⊎-elim (⊎-elim (λ x → refl) λ y → refl) λ y → refl))
    (funextP (⊎-elim (⊎-elim (λ x → refl) λ y → refl) λ y → refl))

--------------------------------------------------------------------------------
-- Injections and copairing

-- | Co-Product Left Inclusion
leftₚ : ∀{P Q : Poly} → P ⇒ (P + Q)
leftₚ = +-unitor-r .bwd ⨟ₚ idₚ +⇒ +-monoid .ε

-- | Co-Product Right Inclusion
rightₚ : ∀{P Q : Poly} → Q ⇒ (P + Q)
rightₚ = +-unitor-l .bwd ⨟ₚ +-monoid .ε +⇒ idₚ

-- | Co-Product eliminator
eitherₚ : ∀{P Q R : Poly} → P ⇒ R → Q ⇒ R → (P + Q) ⇒ R
eitherₚ p⇒r q⇒r .map-base (inl p-base) = p⇒r .map-base p-base
eitherₚ p⇒r q⇒r .map-base (inr q-base) = q⇒r .map-base q-base
eitherₚ p⇒r q⇒r .map-fiber (inl base) = p⇒r .map-fiber base
eitherₚ p⇒r q⇒r .map-fiber (inr base) = q⇒r .map-fiber base

+-split-l : ∀{P : Poly} → P ⇒ P + P
+-split-l .map-base p-base = inl p-base
+-split-l .map-fiber p-base p-fib = p-fib

+-split-r : ∀{P : Poly} → P ⇒ P + P
+-split-r .map-base p-base = inr p-base
+-split-r .map-fiber p-base p-fib = p-fib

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
