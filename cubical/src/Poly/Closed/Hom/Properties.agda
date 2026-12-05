module Poly.Closed.Hom.Properties where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Map
open import Poly.Map.Properties
open import Poly.Monoidal.Tensor
open import Poly.Closed.Hom

--------------------------------------------------------------------------------

⊗-to-hom-hom-to-⊗ : ∀{P Q R : Poly} → (f : P ⇒ [ Q , R ]) → ⊗-to-hom (hom-to-⊗ f) ≡ f
⊗-to-hom-hom-to-⊗ f = ⇒-path (funext λ p-base → ⇒-path refl refl) refl

hom-to-⊗-⊗-to-hom : ∀{P Q R : Poly} → (g : P ⊗ Q ⇒ R) → hom-to-⊗ (⊗-to-hom g) ≡ g
hom-to-⊗-⊗-to-hom g = ⇒-path refl refl

curry-iso : ∀{P Q R : Poly} → Iso (P ⊗ Q ⇒ R) (P ⇒ [ Q , R ])
curry-iso = ⊗-to-hom , iso hom-to-⊗ ⊗-to-hom-hom-to-⊗ hom-to-⊗-⊗-to-hom

curry-equiv : ∀{P Q R : Poly} → (P ⊗ Q ⇒ R) ≃ (P ⇒ [ Q , R ])
curry-equiv = Iso→Equiv curry-iso

curry-path : ∀{P Q R : Poly} → (P ⊗ Q ⇒ R) ≡ (P ⇒ [ Q , R ])
curry-path = ua curry-equiv

hom-is-set-poly : ∀{P Q : Poly} → is-set-poly P → is-set-poly Q → is-set-poly [ P , Q ]
hom-is-set-poly P-set Q-set .base-set = ⇒-is-set P-set Q-set
hom-is-set-poly P-set Q-set .fiber-set f =
  Σ-is-hlevel 2 (P-set .base-set) λ p-base → Q-set .fiber-set (f .map-base p-base)
