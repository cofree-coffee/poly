module Poly.Closed.Hom.Properties where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Poly.Core
open import Poly.Map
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
