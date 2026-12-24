module Poly.Monoidal.Product.Properties where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Product.Base
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor

×⇒-id : ∀{P Q : Poly} → idₚ {P = P} ×⇒ idₚ {P = Q} ≡ idₚ
×⇒-id = ⇒-path refl (funext (λ base → funext λ { (inl fib) → refl ; (inr fib) → refl }))

×⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ×⇒ (h ⨟ₚ j) ≡ f ×⇒ h ⨟ₚ g ×⇒ j
×⇒-⨟ₚ f g h j = ⇒-path refl (funext (λ base → funext λ { (inl fib) → refl ; (inr fib) → refl }))

--------------------------------------------------------------------------------
-- Monoidal structure

×-unitor-l-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ×-unitor-l .fwd ⨟ₚ f ≡ ×-second f ⨟ₚ ×-unitor-l .fwd
×-unitor-l-natural f = ⇒-path refl refl

×-unitor-r-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ×-unitor-r .fwd ⨟ₚ f ≡ ×-first f ⨟ₚ ×-unitor-r .fwd
×-unitor-r-natural f = ⇒-path refl refl

×-assoc-natural
  : ∀{P P' Q Q' R R' : Poly}
  → (f : P ⇒ P') → (g : Q ⇒ Q') → (h : R ⇒ R')
  → f ×⇒ (g ×⇒ h) ⨟ₚ ×-assoc .fwd ≡ ×-assoc .fwd ⨟ₚ (f ×⇒ g) ×⇒ h
×-assoc-natural f g h = ⇒-path refl (funext (λ base → funext (⊎-elim (⊎-elim (λ p-fib → refl) λ q-fib → refl) λ r-fib → refl)))

×-triangle
  : ∀{P Q : Poly}
  → ×-second {P = P} (×-unitor-l {P = Q} .fwd) ≡ ×-assoc .fwd ⨟ₚ ×-first (×-unitor-r .fwd)
×-triangle = ⇒-path refl (funext (λ base → funext (⊎-elim (λ p-fib → refl) λ q-fib → refl)))

×-pentagon
  : ∀{P Q R S : Poly}
  → ×-assoc {P = P} {Q = Q} {R = R ×ₚ S}.fwd ⨟ₚ ×-assoc .fwd
  ≡ ×-second (×-assoc .fwd) ⨟ₚ ×-assoc .fwd ⨟ₚ ×-first (×-assoc .fwd)
×-pentagon = ⇒-path refl (funext (λ base → funext (⊎-elim (⊎-elim (⊎-elim (λ p-fib → refl) λ q-fib → refl) λ r-fib → refl) λ s-fib → refl)))

--------------------------------------------------------------------------------
-- Projections and pairing

&&&-η : ∀{P Q R : Poly} → (h : R ⇒ (P ×ₚ Q)) → (h ⨟ₚ ×ₚ-fst) &&& (h ⨟ₚ ×ₚ-snd) ≡ h
&&&-η h = ⇒-path (funext (λ x → refl)) (funext (λ x → funext (⊎-elim (λ y → refl) λ y → refl)))

--------------------------------------------------------------------------------
-- Comonoid structure

×-left-counit
  : ∀{P : Poly}
  → ×-comultiply {P} ⨟ₚ ×-counit ×⇒ idₚ ≡ ×-unitor-l .bwd
×-left-counit = ⇒-path refl (funext (λ p-base → funext (⊎-elim (λ ()) λ p-fib → refl)))

×-right-counit
  : ∀{P : Poly}
  → ×-comultiply {P} ⨟ₚ idₚ ×⇒ ×-counit ≡ ×-unitor-r .bwd
×-right-counit = ⇒-path refl (funext (λ p-base → funext (⊎-elim (λ p-fib → refl) (λ ()))))

×-coassociativity
  : ∀{P : Poly}
  → ×-comultiply {P} ⨟ₚ idₚ ×⇒ ×-comultiply ≡ ×-comultiply ⨟ₚ ×-comultiply ×⇒ idₚ ⨟ₚ ×-assoc .bwd
×-coassociativity = ⇒-path (funext (λ p-base → refl)) (funext (λ p-base → funext (⊎-elim (λ p-fib → refl) (⊎-elim (λ p-fib → refl) λ p-fib → refl))))

--------------------------------------------------------------------------------
-- Extension

-- | The functor of a product of polynomials is the product of their functors, as a path.
×ₚ-⟦⟧-path : ∀{P Q : Poly} → ⟦ P ×ₚ Q ⟧ ≡ λ X → (⟦ P ⟧ X × ⟦ Q ⟧ X)
×ₚ-⟦⟧-path {P = P} {Q = Q} = funext (λ X → ua (×ₚ-⟦⟧ {P = P} {Q = Q}))
