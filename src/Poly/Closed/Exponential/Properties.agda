module Poly.Closed.Exponential.Properties where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Closed.Exponential.Base
open import Poly.Functor
open import Poly.Prelude

--------------------------------------------------------------------------------

-- | The functor of the tensor hom is a retract of the closure of Day
-- convolution. The other round trip needs naturality in B and C, which 'exp'
-- does not state.
⟦⟧-[~>]-to-from
  : ∀{P Q : Poly} {X : Type} (x : ⟦ [ P ~> Q ] ⟧ X)
  → ⟦⟧-[~>]-to {P = P} {Q = Q} (⟦⟧-[~>]-from {P = P} {Q = Q} x) ≡ x
⟦⟧-[~>]-to-from (bases , fib) = Σ-pathp refl (funext (λ { (p-base , q-fib , inr tt) → refl }))
