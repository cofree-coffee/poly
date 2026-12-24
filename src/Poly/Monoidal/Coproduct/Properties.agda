module Poly.Monoidal.Coproduct.Properties where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Coproduct.Base
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor

+⇒-id : ∀{P Q : Poly} → idₚ {P = P} +⇒ idₚ {P = Q} ≡ idₚ
+⇒-id =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (λ q-base → refl)))
    (funextP (⊎-elim (λ p-base → refl) (λ q-base → refl)))

+⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) +⇒ (h ⨟ₚ j) ≡ f +⇒ h ⨟ₚ g +⇒ j
+⇒-⨟ₚ f g h j =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) λ q-base → refl))
    (funextP (⊎-elim (λ p-base → refl) (λ q-base → refl)))

--------------------------------------------------------------------------------
-- Monoidal structure

+-unitor-l-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → +-unitor-l .fwd ⨟ₚ f ≡ +-second f ⨟ₚ +-unitor-l .fwd
+-unitor-l-natural f =
  ⇒-path
    (funext (⊎-elim (λ ()) λ y → refl))
    (funextP (⊎-elim (λ ()) (λ y → refl)))

+-unitor-r-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → +-unitor-r .fwd ⨟ₚ f ≡ +-first f ⨟ₚ +-unitor-r .fwd
+-unitor-r-natural f =
  ⇒-path
    (funext (⊎-elim (λ x → refl) λ ()))
    (funextP (⊎-elim (λ x → refl) λ ()))

+-assoc-natural
  : ∀{P P' Q Q' R R' : Poly}
  → (f : P ⇒ P') → (g : Q ⇒ Q') → (h : R ⇒ R')
  → f +⇒ (g +⇒ h) ⨟ₚ +-assoc .fwd ≡ +-assoc .fwd ⨟ₚ (f +⇒ g) +⇒ h
+-assoc-natural f g h =
  ⇒-path
    (funext (⊎-elim (λ x → refl) (⊎-elim (λ x → refl) λ y → refl)))
    (funextP (⊎-elim (λ x → refl) (⊎-elim (λ x → refl) λ y → refl)))

+-triangle
  : ∀{P Q : Poly}
  → +-second {P = P} (+-unitor-l {P = Q} .fwd) ≡ +-assoc .fwd ⨟ₚ +-first (+-unitor-r .fwd)
+-triangle =
  ⇒-path
    (funext (⊎-elim (λ x → refl) (⊎-elim (λ ()) λ y → refl)))
    (funextP (⊎-elim (λ x → refl) (⊎-elim (λ ()) λ y → refl)))

+-pentagon
  : ∀{P Q R S : Poly}
  → +-assoc {P = P} {Q = Q} {R = R + S}.fwd ⨟ₚ +-assoc .fwd
  ≡ +-second (+-assoc .fwd) ⨟ₚ +-assoc .fwd ⨟ₚ +-first (+-assoc .fwd)
+-pentagon =
  ⇒-path
    (funext (⊎-elim (λ x → refl) (⊎-elim (λ x → refl) (⊎-elim (λ x → refl) λ y → refl))))
    (funextP (⊎-elim (λ x → refl) (⊎-elim (λ x → refl) (⊎-elim (λ x → refl) λ y → refl))))

--------------------------------------------------------------------------------
-- Extension

-- | The functor of a coproduct of polynomials is the coproduct of their functors, as a path.
⟦⟧-+-path : ∀{P Q : Poly} → ⟦ P + Q ⟧ ≡ λ X → (⟦ P ⟧ X ⊎ ⟦ Q ⟧ X)
⟦⟧-+-path = funext λ X → ua ⟦⟧-+
