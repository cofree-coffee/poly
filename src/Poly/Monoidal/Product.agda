{-# OPTIONS --type-in-type #-}
module Poly.Monoidal.Product where

--------------------------------------------------------------------------------

open import Data.Unit
open import Data.Product using (_×_; _,_; ∃-syntax; Σ-syntax; proj₁; proj₂)
open import Data.Sum using (_⊎_; [_,_]; inj₁; inj₂)
open import Function using (_∘_)
open import Poly
open import Poly.Functor
open import Poly.Algebra.Comonoid
open import Poly.Functor.Set

open _≃_

--------------------------------------------------------------------------------

-- | P × Q
--
-- The Binary Categorical Product
--
-- Σ[ (i , j) ∈ P .Base × Q .Base ] x^(aᵢ + bⱼ)
infixr 7 _×ₚ_
_×ₚ_ : Poly → Poly → Poly
(P ×ₚ Q) .Base  =  P .Base × Q .Base
(P ×ₚ Q) .Fiber (p-base , q-base) = P .Fiber p-base ⊎ Q .Fiber q-base

_×ₚ⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ×ₚ R ⇒ Q ×ₚ Z
(p⇒q ×ₚ⇒ r⇒z) .map-base (p-base , r-base) = (map-base p⇒q p-base) , (map-base r⇒z r-base)
(p⇒q ×ₚ⇒ r⇒z) .map-fiber (p-base , r-base) (inj₁ q-fib) = inj₁ (map-fiber p⇒q p-base q-fib)
(p⇒q ×ₚ⇒ r⇒z) .map-fiber (p-base , r-base) (inj₂ z-fib) = inj₂ (map-fiber r⇒z r-base z-fib)

×-monoid : ∀{P : Poly} → ProposedComonoid (_×ₚ_) 𝟙
ProposedComonoid.P (×-monoid {P}) = P
map-base (ProposedComonoid.e ×-monoid) p-base = tt
map-fiber (ProposedComonoid.e ×-monoid) base ()
map-base (ProposedComonoid._⋆_ ×-monoid) p-base = p-base , p-base
map-fiber (ProposedComonoid._⋆_ ×-monoid) base (inj₁ p-fib) = p-fib
map-fiber (ProposedComonoid._⋆_ ×-monoid) base (inj₂ p-fib) = p-fib

-- | _×ₚ_ fst eliminator
×ₚ-fst : ∀{P Q : Poly} → (P ×ₚ Q) ⇒ P
×ₚ-fst .map-base (p-base , q-base) = p-base
×ₚ-fst .map-fiber (p-base , q-base) p-fib = inj₁ p-fib

-- | _×ₚ_ snd eliminator
×ₚ-snd : ∀{P Q : Poly} → (P ×ₚ Q) ⇒ Q
×ₚ-snd .map-base (p-base , q-base) = q-base
×ₚ-snd .map-fiber (p-base , q-base) q-fib = inj₂ q-fib

×ₚ-swap : ∀{P Q : Poly} → (P ×ₚ Q) ⇒ (Q ×ₚ P)
×ₚ-swap .map-base (p-base , q-base) = q-base , p-base
×ₚ-swap .map-fiber (p-base , q-base) (inj₁ q-fib) = inj₂ q-fib
×ₚ-swap .map-fiber (p-base , q-base) (inj₂ p-fib) = inj₁ p-fib

×ₚ-dupe : ∀{P : Poly} → P ⇒ P ×ₚ P
×ₚ-dupe .map-base p-base =  p-base , p-base
×ₚ-dupe .map-fiber p-base (inj₁ p-fib) = p-fib
×ₚ-dupe .map-fiber p-base (inj₂ p-fib) = p-fib

_&&&_ : ∀{P Q R : Poly} → R ⇒ P → R ⇒ Q → R ⇒ (P ×ₚ Q)
(f &&& g) .map-base r-base =  map-base f r-base , map-base g r-base
(f &&& g) .map-fiber r-base (inj₁ p-fib) = map-fiber f r-base p-fib
(f &&& g) .map-fiber r-base (inj₂ q-fib) = map-fiber g r-base q-fib

×ₚ-⟦⟧ : ∀{P Q : Poly} → ⟦ P ×ₚ Q ⟧ ≃ ⟦ P ⟧ ×₁ ⟦ Q ⟧
×ₚ-⟦⟧ .to ((p-base , q-base) , f) = (p-base , λ p-fib → f (inj₁ p-fib)) , (q-base , λ q-fib → f (inj₂ q-fib))
×ₚ-⟦⟧ .from ((p-base , f) , (q-base , g)) = (p-base , q-base) , [ f , g ]
