module Poly.Map.Properties where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Poly.Core
open import Poly.Map

--------------------------------------------------------------------------------

⨟ₚ-idl : ∀{P Q : Poly} → (f : P ⇒ Q) → (idₚ ⨟ₚ f) ≡ f
⨟ₚ-idl f = ⇒-path refl refl

⨟ₚ-idr : ∀{P Q : Poly} → (f : P ⇒ Q) → (f ⨟ₚ idₚ) ≡ f
⨟ₚ-idr f = ⇒-path refl refl

⨟ₚ-assoc : ∀{P Q R Z : Poly} → (f : P ⇒ Q) → (g : Q ⇒ R) → (h : R ⇒ Z) → ((f ⨟ₚ g) ⨟ₚ h) ≡ (f ⨟ₚ (g ⨟ₚ h))
⨟ₚ-assoc f g h = ⇒-path refl refl
