{-# OPTIONS --allow-unsolved-metas #-}
module Poly.Data.Map where

--------------------------------------------------------------------------------

open import Poly.Prelude hiding (Map)
open import Data.Bool.Base using (or; is-true)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Poly
open import Poly.Functor

--------------------------------------------------------------------------------

Mapₚ : (K : Type) → Poly
(Mapₚ K) .Base = K → Bool
Mapₚ K .Fiber = λ k→bool →  Σ[ k ∈ K ] is-true (k→bool k)

Map : (K : Type) → (V : Type) → Type
Map K V = ⟦ Mapₚ K ⟧ V

lookup : ∀{K V : Type} → Map K V → K → Maybe V 
lookup (k→Bool , getter) k with k→Bool k in eq
... | false = nothing
... | true = just (getter (k , substᵢ is-true (symᵢ eq) tt))

insert : ∀{K V : Type} → (K → K → Bool) → K → V → Map K V → Map K V
insert _≗_ k v (k→Bool , getter) = (λ k₁ → or (k ≗ k₁) (k→Bool k₁)) , λ where
  (k , prf) → {!!}
