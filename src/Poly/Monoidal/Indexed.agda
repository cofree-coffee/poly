{-# OPTIONS --type-in-type #-}
module Poly.Monoidal.Indexed where

--------------------------------------------------------------------------------

open import Data.Product using (_,_; ∃-syntax; Σ-syntax; proj₁; proj₂)
open import Function using (_∘_)
open import Poly
open import Poly.Functor
open import Poly.Functor.Set

open _≃_

--------------------------------------------------------------------------------

-- | Index sums
Sum : (I : Set) → (I → Poly) → Poly
Sum I P .Base = ∃[ i ] P i .Base
Sum I P .Fiber (i , p-base) = P i .Fiber p-base

infix 2 Sum
syntax Sum I (λ i → P) = Σₚ[ i ∈ I ] P

⟦⟧-Sum : {I : Set} → {P : I → Poly} → ⟦ Σₚ[ i ∈ I ] (P i) ⟧ ≃ (Σ₁[ i ∈ I ] ⟦ P i ⟧)
⟦⟧-Sum .to ((i , p-base) , f) = i , p-base , f
⟦⟧-Sum .from (i , p-base , f) = (i , p-base) , f

--------------------------------------------------------------------------------

-- | p ×ₚ q can be recovered as Product Bool (if _ then q else p)
Product : (I : Set) → (I → Poly) → Poly
(Product I f) .Base = ∀ (i : I) → f i .Base
(Product I f) .Fiber bases = Σ[ i ∈ I ] (f i) .Fiber (bases i)

infix 2 Product
syntax Product I (λ i → P) = Πₚ[ i ∈ I ] P

⟦⟧-Product : {I : Set} {P : I → Poly} → ⟦ Πₚ[ i ∈ I ] P i ⟧ ≃ (Π₁[ i ∈ I ] ⟦ P i ⟧)
⟦⟧-Product .to (p-base , f) i = p-base i , λ p-fib → f (i , p-fib)
⟦⟧-Product .from f = proj₁ ∘ f , λ (i , p-fib) → proj₂ (f i) p-fib
