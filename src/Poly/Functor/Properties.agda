module Poly.Functor.Properties where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Functor

--------------------------------------------------------------------------------

⟦⟧-monomial : ∀{S T : Type} → ⟦ monomial S T ⟧ ≡ (λ X → S × (T → X))
⟦⟧-monomial = refl
