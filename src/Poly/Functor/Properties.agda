module Poly.Functor.Properties where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Functor
open import Poly.Functor.Set

--------------------------------------------------------------------------------

⟦⟧-monomial : ∀{S T : Type} → ⟦ monomial S T ⟧ ≡ (λ _ → S) ×₁ (λ X → T → X)
⟦⟧-monomial = refl
