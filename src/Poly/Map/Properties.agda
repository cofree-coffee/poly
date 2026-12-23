module Poly.Map.Properties where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Map.Base

--------------------------------------------------------------------------------

⨟ₚ-idl : ∀{P Q : Poly} → (f : P ⇒ Q) → idₚ ⨟ₚ f ≡ f
⨟ₚ-idl f = ⇒-path refl refl

⨟ₚ-idr : ∀{P Q : Poly} → (f : P ⇒ Q) → f ⨟ₚ idₚ ≡ f
⨟ₚ-idr f = ⇒-path refl refl

⨟ₚ-assoc : ∀{P Q R Z : Poly} → (f : P ⇒ Q) → (g : Q ⇒ R) → (h : R ⇒ Z) → (f ⨟ₚ g) ⨟ₚ h ≡ f ⨟ₚ (g ⨟ₚ h)
⨟ₚ-assoc f g h = ⇒-path refl refl

⇒-is-set : ∀{P Q : Poly} → is-set-poly P → is-set-poly Q → is-set (P ⇒ Q)
⇒-is-set {P} {Q} P-set Q-set =
  Iso→is-hlevel 2 ⇒-iso
    (Σ-is-hlevel 2 (fun-is-hlevel 2 (Q-set .base-set)) λ f →
      Π-is-hlevel 2 λ base → fun-is-hlevel 2 (P-set .fiber-set base))
