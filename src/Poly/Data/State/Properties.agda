module Poly.Data.State.Properties where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Data.State.Base
open import Poly.Functor
open import Poly.Prelude
open import Poly.Map.Iso

--------------------------------------------------------------------------------

-- state S is a monomial.
state-monomial : ∀{S : Type} → state S ≅ₚ (S → S) y^ S
state-monomial .fwd .map-base base s = base .map-fiber s tt
state-monomial .fwd .map-fiber base s = s , tt
state-monomial .bwd .map-base base .map-base s = tt
state-monomial .bwd .map-base f .map-fiber s tt = f s
state-monomial .bwd .map-fiber f (s , tt) = s
state-monomial .fwd-bwd = ⇒-path (funext (λ x → ⇒-path refl refl)) (funext λ x → funext λ y → refl)
state-monomial .bwd-fwd = ⇒-path refl refl

state-equiv : ∀{S A : Type} → ⟦ state S ⟧ A ≃ (S → A × S)
state-equiv .fst (base , fib) s = fib (s , tt) , base .map-fiber s tt
state-equiv .snd =
  is-iso→is-equiv
    (iso
      (λ f → record { map-base = λ x → tt ; map-fiber = λ s tt → f s .snd } , λ x → f (x .fst) .fst)
      (λ x → refl)
      λ x → Σ-pathp (⇒-path refl refl) refl
    )
