{-# OPTIONS --type-in-type #-}
module Poly.Monoidal.Tensor where

--------------------------------------------------------------------------------

open import Data.Unit
open import Data.Product using (_×_; _,_)
open import Function using (const; id)
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Algebra.Comonoid
open import Poly.Algebra.Monoid
open import Poly.Functor.Set

open _≃_

--------------------------------------------------------------------------------

-- | P ⊗ Q
-- Also called the Parallel Product of two Polynomials
--
-- P ⊗ Q ≔ ∑[ i ∈ P .Base × Q .Base ] y^(aᵢ × bⱼ)
infixr 7 _⊗_
_⊗_ : Poly → Poly → Poly
(P ⊗ Q) .Base  = Base P × Base Q
(P ⊗ Q) .Fiber (p-base , q-base) = Fiber P p-base × Fiber Q q-base

-- | A helper function to help Agda resolve equality with no-eta-expansion.
compute-tensor
  : ∀ {S T A B : Set}
  → S y^ T ⊗ A y^ B ⇒ (S × A) y^ (T × B)
map-base compute-tensor = id
map-fiber compute-tensor = const id

uncompute-tensor
  : ∀ {S T A B : Set}
  → (S × A) y^ (T × B) ⇒ S y^ T ⊗ A y^ B 
map-base uncompute-tensor = id
map-fiber uncompute-tensor = const id

-- | Functorial Action of _⊗_
_⊗⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⊗ R ⇒ Q ⊗ Z
(p⇒q ⊗⇒ r⇒z) .map-base (p-base , r-base) = (map-base p⇒q p-base) , (map-base r⇒z r-base)
(p⇒q ⊗⇒ r⇒z) .map-fiber (p-base , r-base) (q-fib , z-fib) = (map-fiber p⇒q p-base q-fib) , (map-fiber r⇒z r-base z-fib)

⊗-swap : ∀{P Q : Poly} → P ⊗ Q ⇒ Q ⊗ P
⊗-swap .map-base (p-base , q-base) = q-base , p-base
⊗-swap .map-fiber base (q-fib , p-fib) = p-fib , q-fib

⊗-first : ∀{P Q R : Poly} → P ⇒ R → P ⊗ Q ⇒ R ⊗ Q
⊗-first f = f ⊗⇒ idₚ

⊗-second : ∀{P Q R : Poly} → Q ⇒ R → P ⊗ Q ⇒ P ⊗ R
⊗-second g = idₚ ⊗⇒ g

⊗-split-l : ∀{P : Poly} → P ⇒ P ⊗ P
⊗-split-l .map-base p-base =  p-base , p-base
⊗-split-l .map-fiber p-base (f , g) = f

⊗-split-r : ∀{P : Poly} → P ⇒ P ⊗ P
⊗-split-r .map-base p-base =  p-base , p-base
⊗-split-r .map-fiber p-base (f , g) = g

⊗-unit-l : ∀{P : Poly} → ProposedIso (𝕐 ⊗ P) P
map-base (fwd ⊗-unit-l) (tt , p-base) = p-base
map-fiber (fwd ⊗-unit-l) (tt , p-base) p-fiber = tt , p-fiber
map-base (bwd ⊗-unit-l) p-base = tt , p-base
map-fiber (bwd ⊗-unit-l) p-base (tt , p-fib) = p-fib

⊗-unit-r : ∀{P : Poly} → ProposedIso (P ⊗ 𝕐) P
fwd ⊗-unit-r = ⊗-swap ⨟ₚ ⊗-unit-l .fwd
bwd ⊗-unit-r = ⊗-unit-l .bwd ⨟ₚ ⊗-swap

⊗-assoc : ∀{P Q R : Poly} → ProposedIso (P ⊗ (Q ⊗ R)) ((P ⊗ Q) ⊗ R)
map-base (fwd ⊗-assoc) (p-base , q-base , r-base) = (p-base , q-base) , r-base
map-fiber (fwd ⊗-assoc) _ ((p-fib , q-fib) , r-fib) = p-fib , (q-fib , r-fib)
map-base (bwd ⊗-assoc) ((p-base , q-base) , r-base) = (p-base , q-base , r-base)
map-fiber (bwd ⊗-assoc) _ (p-fib , (q-fib , r-fib)) = ((p-fib , q-fib) , r-fib)

-- | The parallel product represents day convolution.
⊗-⟦⟧ : ∀{P Q : Poly} → ⟦ P ⊗ Q ⟧ ≃ day ⟦ P ⟧ ⟦ Q ⟧
⊗-⟦⟧ {P = P} {Q = Q} .to ((p-base , q-base) , f) = P .Fiber p-base , Q .Fiber q-base , (λ p-fib q-fib → f (p-fib , q-fib)) , (p-base , id) , (q-base , id)
⊗-⟦⟧ .from (B , C , f , (p-base , b) , (q-base , c)) = (p-base , q-base) , λ (p-fib , q-fib) → f (b p-fib) (c q-fib)
