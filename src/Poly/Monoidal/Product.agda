module Poly.Monoidal.Product where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr; [_,_])
open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Functor
open import Poly.Prelude

--------------------------------------------------------------------------------

-- | P × Q
--
-- The Binary Categorical Product
--
-- Σ[ (i , j) ∈ P .Base × Q .Base ] x^(aᵢ + bⱼ)
infixr 25 _×ₚ_
_×ₚ_ : Poly → Poly → Poly
(P ×ₚ Q) .Base  =  P .Base × Q .Base
(P ×ₚ Q) .Fiber (p-base , q-base) = P .Fiber p-base ⊎ Q .Fiber q-base

--------------------------------------------------------------------------------
-- Functorial action

infixr 45 _×⇒_
_×⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ×ₚ R ⇒ Q ×ₚ Z
(p⇒q ×⇒ r⇒z) .map-base (p-base , r-base) = p⇒q .map-base p-base , r⇒z .map-base r-base
(p⇒q ×⇒ r⇒z) .map-fiber (p-base , r-base) (inl q-fib) = inl (p⇒q .map-fiber p-base q-fib)
(p⇒q ×⇒ r⇒z) .map-fiber (p-base , r-base) (inr z-fib) = inr (r⇒z .map-fiber r-base z-fib)

×-bimap : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ×ₚ R ⇒ Q ×ₚ Z
×-bimap = _×⇒_

×-first : ∀{P Q R : Poly} → P ⇒ Q → P ×ₚ R ⇒ Q ×ₚ R
×-first f = f ×⇒ idₚ

×-second : ∀{P Q R : Poly} → P ⇒ Q → R ×ₚ P ⇒ R ×ₚ Q
×-second f = idₚ ×⇒ f

--------------------------------------------------------------------------------
-- Projections and pairing

-- | _×ₚ_ fst eliminator
×ₚ-fst : ∀{P Q : Poly} → (P ×ₚ Q) ⇒ P
×ₚ-fst .map-base (p-base , q-base) = p-base
×ₚ-fst .map-fiber (p-base , q-base) p-fib = inl p-fib

-- | _×ₚ_ snd eliminator
×ₚ-snd : ∀{P Q : Poly} → (P ×ₚ Q) ⇒ Q
×ₚ-snd .map-base (p-base , q-base) = q-base
×ₚ-snd .map-fiber (p-base , q-base) q-fib = inr q-fib

infixr 45 _&&&_
_&&&_ : ∀{P Q R : Poly} → R ⇒ P → R ⇒ Q → R ⇒ (P ×ₚ Q)
(f &&& g) .map-base r-base =  map-base f r-base , map-base g r-base
(f &&& g) .map-fiber r-base (inl p-fib) = map-fiber f r-base p-fib
(f &&& g) .map-fiber r-base (inr q-fib) = map-fiber g r-base q-fib

×ₚ-dupe : ∀{P : Poly} → P ⇒ P ×ₚ P
×ₚ-dupe .map-base p-base =  p-base , p-base
×ₚ-dupe .map-fiber p-base (inl p-fib) = p-fib
×ₚ-dupe .map-fiber p-base (inr p-fib) = p-fib

--------------------------------------------------------------------------------
-- Symmetry

×ₚ-swap : ∀{P Q : Poly} → (P ×ₚ Q) ⇒ (Q ×ₚ P)
×ₚ-swap .map-base (p-base , q-base) = q-base , p-base
×ₚ-swap .map-fiber (p-base , q-base) (inl q-fib) = inr q-fib
×ₚ-swap .map-fiber (p-base , q-base) (inr p-fib) = inl p-fib

--------------------------------------------------------------------------------
-- Comonoids

-- ×-monoid : ∀{P : Poly} → ProposedComonoid (_×ₚ_) 𝟙
-- ×-monoid {P} .ProposedComonoid.P = P
-- ×-monoid .ProposedComonoid.e .map-base p-base = tt
-- ×-monoid .ProposedComonoid.e .map-fiber base ()
-- ×-monoid .ProposedComonoid._⋆_ .map-base p-base = p-base , p-base
-- ×-monoid .ProposedComonoid._⋆_ .map-fiber base (inl p-fib) = p-fib
-- ×-monoid .ProposedComonoid._⋆_ .map-fiber base (inr p-fib) = p-fib

--------------------------------------------------------------------------------
-- Extension

-- | The functor of a product of polynomials is the product of their functors.
×ₚ-⟦⟧ : ∀{P Q : Poly} {X : Type} → ⟦ P ×ₚ Q ⟧ X ≃ (⟦ P ⟧ X × ⟦ Q ⟧ X)
×ₚ-⟦⟧ .fst ((p-base , q-base) , fib) = (p-base , (λ x → fib (inl x))) , q-base , (λ x → fib (inr x))
×ₚ-⟦⟧ .snd =
  is-iso→is-equiv
    (iso
      (λ { ((p-base , p-fib) , q-base , q-fib) → (p-base , q-base) , (λ { (inl x) → p-fib x ; (inr x) → q-fib x }) })
      (λ x → refl)
      λ { ((p-base , q-base) , fib) → Σ-pathp refl (funext (λ { (inl x) → refl ; (inr x) → refl })) })
