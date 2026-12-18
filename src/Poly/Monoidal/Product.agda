module Poly.Monoidal.Product where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr; [_,_])
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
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

×-first : ∀{P Q R : Poly} → P ⇒ R → P ×ₚ Q ⇒ R ×ₚ Q
×-first f = f ×⇒ idₚ

×-second : ∀{P Q R : Poly} → Q ⇒ R → P ×ₚ Q ⇒ P ×ₚ R
×-second f = idₚ ×⇒ f

--------------------------------------------------------------------------------
-- Unitors and associator

×-unit-l : {P : Poly} → (𝟙 ×ₚ P) ≅ₚ P
×-unit-l .fwd .map-base (tt , p-base) = p-base
×-unit-l .fwd .map-fiber (tt , p-base) p-fib = inr p-fib
×-unit-l .bwd .map-base p-base = tt , p-base
×-unit-l .bwd .map-fiber p-base (inr p-fib) = p-fib
×-unit-l .fwd-bwd = ⇒-path refl (funext (λ x → funext (⊎-elim (λ ()) (λ p-fib → refl))))
×-unit-l .bwd-fwd = ⇒-path (funext (λ p-base → refl)) refl

×-unit-r : {P : Poly} → (P ×ₚ 𝟙) ≅ₚ P
×-unit-r .fwd .map-base (p-base , tt) = p-base
×-unit-r .fwd .map-fiber (p-base , tt) p-fib = inl p-fib
×-unit-r .bwd .map-base p-base = p-base , tt
×-unit-r .bwd .map-fiber p-base (inl p-fib) = p-fib
×-unit-r .fwd-bwd = ⇒-path (funext λ p-base → refl) (funext (λ (p-base , tt) → funext (⊎-elim (λ x → refl) λ ())))
×-unit-r .bwd-fwd = ⇒-path (funext (λ p-base → refl)) (funext (λ p-base → funext λ p-fib → refl))

×-assoc : ∀{P Q R : Poly} → P ×ₚ (Q ×ₚ R) ≅ₚ (P ×ₚ Q) ×ₚ R
×-assoc .fwd .map-base (p-base , q-base , r-base) = (p-base , q-base) , r-base
×-assoc .fwd .map-fiber (p-base , q-base , r-base) (inl (inl p-fib)) = inl p-fib
×-assoc .fwd .map-fiber (p-base , q-base , r-base) (inl (inr q-fib)) = inr (inl q-fib)
×-assoc .fwd .map-fiber (p-base , q-base , r-base) (inr r-fib) = inr (inr r-fib)
×-assoc .bwd .map-base ((p-base , q-base) , r-base) = p-base , (q-base , r-base)
×-assoc .bwd .map-fiber ((p-base , q-base) , r-base) (inl p-fib) = inl (inl p-fib)
×-assoc .bwd .map-fiber ((p-base , q-base) , r-base) (inr (inl q-fib)) = inl (inr q-fib)
×-assoc .bwd .map-fiber ((p-base , q-base) , r-base) (inr (inr r-fib)) = inr r-fib
×-assoc .fwd-bwd = ⇒-path refl (funext (λ (p-base , q-base , r-base ) → funext (⊎-elim (λ p-fib → refl) (⊎-elim (λ q-fib → refl) λ r-fib → refl))))
×-assoc .bwd-fwd = ⇒-path (funext (λ (p-base , qr-base) → refl)) (funext (λ base → funext (⊎-elim (⊎-elim (λ x → refl) λ y → refl) λ y → refl)))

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

--------------------------------------------------------------------------------
-- Symmetry

×ₚ-swap : ∀{P Q : Poly} → (P ×ₚ Q) ⇒ (Q ×ₚ P)
×ₚ-swap .map-base (p-base , q-base) = q-base , p-base
×ₚ-swap .map-fiber (p-base , q-base) (inl q-fib) = inr q-fib
×ₚ-swap .map-fiber (p-base , q-base) (inr p-fib) = inl p-fib

--------------------------------------------------------------------------------
-- Comonoid structure

×-counit : ∀{P : Poly} → P ⇒ 𝟙
×-counit .map-base p-base = tt
×-counit .map-fiber p-base ()

×-comultiply : ∀{P : Poly} → P ⇒ P ×ₚ P
×-comultiply .map-base p-base = p-base , p-base
×-comultiply .map-fiber p-base (inl p-fib) = p-fib
×-comultiply .map-fiber p-base (inr p-fib) = p-fib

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
