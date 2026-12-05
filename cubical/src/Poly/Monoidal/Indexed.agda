module Poly.Monoidal.Indexed where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly
open import Poly.Functor
open import Poly.Functor.Set

open _≃₁_

--------------------------------------------------------------------------------

-- | Index sums
Sum : (I : Type) → (I → Poly) → Poly
Sum I P .Base = Σ[ i ∈ I ] P i .Base
Sum I P .Fiber (i , p-base) = P i .Fiber p-base

infix 2 Sum
syntax Sum I (λ i → P) = Σₚ[ i ∈ I ] P

⟦⟧-Sum : {I : Type} → {P : I → Poly} → ⟦ Σₚ[ i ∈ I ] (P i) ⟧ ≃₁ (Σ₁[ i ∈ I ] ⟦ P i ⟧)
⟦⟧-Sum .to ((i , p-base) , f) = i , p-base , f
⟦⟧-Sum .from (i , p-base , f) = (i , p-base) , f

--------------------------------------------------------------------------------

-- | p ×ₚ q can be recovered as Product Bool (if _ then q else p)
Product : (I : Type) → (I → Poly) → Poly
(Product I f) .Base = ∀ (i : I) → f i .Base
(Product I f) .Fiber bases = Σ[ i ∈ I ] (f i) .Fiber (bases i)

infix 2 Product
syntax Product I (λ i → P) = Πₚ[ i ∈ I ] P

⟦⟧-Product : {I : Type} {P : I → Poly} → ⟦ Πₚ[ i ∈ I ] P i ⟧ ≃₁ (Π₁[ i ∈ I ] ⟦ P i ⟧)
⟦⟧-Product .to (p-base , f) i = p-base i , λ p-fib → f (i , p-fib)
⟦⟧-Product .from f = fst ∘ f , λ (i , p-fib) → snd (f i) p-fib
