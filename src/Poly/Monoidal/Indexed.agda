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
Sum I P .Fiber (i , ptag) = P i .Fiber ptag

infix 2 Sum
syntax Sum I (λ i → P) = Σₚ[ i ∈ I ] P

⟦⟧-Sum : {I : Set} → {P : I → Poly} → ⟦ Σₚ[ i ∈ I ] (P i) ⟧ ≃ (Σ₁[ i ∈ I ] ⟦ P i ⟧)
⟦⟧-Sum .to ((i , ptag) , f) = i , ptag , f
⟦⟧-Sum .from (i , ptag , f) = (i , ptag) , f

--------------------------------------------------------------------------------

-- | p ×ₚ q can be recovered as Product Bool (if _ then q else p)
Product : (I : Set) → (I → Poly) → Poly
(Product I f) .Base = ∀ (i : I) → f i .Base
(Product I f) .Fiber tags = Σ[ i ∈ I ] (f i) .Fiber (tags i)

infix 2 Product
syntax Product I (λ i → P) = Πₚ[ i ∈ I ] P

⟦⟧-Product : {I : Set} {P : I → Poly} → ⟦ Πₚ[ i ∈ I ] P i ⟧ ≃ (Π₁[ i ∈ I ] ⟦ P i ⟧)
⟦⟧-Product .to (ptag , f) i = ptag i , λ pargs → f (i , pargs)
⟦⟧-Product .from f = proj₁ ∘ f , λ (i , pargs) → proj₂ (f i) pargs
