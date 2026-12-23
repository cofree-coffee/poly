module Poly.Monoidal.Indexed.Properties where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Functor
open import Poly.Monoidal.Indexed.Base
open import Poly.Prelude

--------------------------------------------------------------------------------

-- | The functor of an indexed sum of polynomials is the indexed sum of their functors, as a path.
⟦⟧-Sum-path : {I : Type} → {P : I → Poly} → ⟦ Σₚ[ i ∈ I ] (P i) ⟧ ≡ λ X → (Σ[ i ∈ I ] ⟦ P i ⟧ X)
⟦⟧-Sum-path {P = P} = funext λ X → ua (⟦⟧-Sum {P = P})

-- | The functor of an indexed product of polynomials is the indexed product of their functors, as a path.
⟦⟧-Product-path : {I : Type} {P : I → Poly} → ⟦ Πₚ[ i ∈ I ] P i ⟧ ≡ λ X → ((i : I) → ⟦ P i ⟧ X)
⟦⟧-Product-path {P = P} = funext (λ X → ua (⟦⟧-Product {P = P}))
