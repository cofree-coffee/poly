module Poly.Monoidal.Tensor where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Poly.Core
open import Poly.Map

--------------------------------------------------------------------------------

-- | P ⊗ Q
-- Also called the Parallel Product of two Polynomials
--
-- P ⊗ Q ≔ ∑[ i ∈ P .Base × Q .Base ] y^(aᵢ × bⱼ)
infixr 25 _⊗_
_⊗_ : Poly → Poly → Poly
(P ⊗ Q) .Base  = Base P × Base Q
(P ⊗ Q) .Fiber (p-base , q-base) = Fiber P p-base × Fiber Q q-base
(P ⊗ Q) .Base-set = ×-is-hlevel 2 (P .Base-set) (Q .Base-set)
(P ⊗ Q) .Fiber-set (p-base , q-base) = ×-is-hlevel 2 (P .Fiber-set p-base) (Q .Fiber-set q-base)

-- | Functorial Action of _⊗_
infixr 45 _⊗⇒_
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

-- | A helper function to help Agda resolve equality with no-eta-expansion.
compute-tensor
  : ∀ {S T A B : Type}
  → ⦃ _ : H-Level S 2 ⦄ ⦃ _ : H-Level T 2 ⦄ ⦃ _ : H-Level A 2 ⦄ ⦃ _ : H-Level B 2 ⦄
  → S y^ T ⊗ A y^ B ⇒ (S × A) y^ (T × B)
map-base compute-tensor = id
map-fiber compute-tensor = λ _ → id

uncompute-tensor
  : ∀ {S T A B : Type}
  → ⦃ _ : H-Level S 2 ⦄ ⦃ _ : H-Level T 2 ⦄ ⦃ _ : H-Level A 2 ⦄ ⦃ _ : H-Level B 2 ⦄
  → (S × A) y^ (T × B) ⇒ S y^ T ⊗ A y^ B
map-base uncompute-tensor = id
map-fiber uncompute-tensor = λ _ → id
