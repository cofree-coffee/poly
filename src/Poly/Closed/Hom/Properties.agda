module Poly.Closed.Hom.Properties where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Map
open import Poly.Map.Properties
open import Poly.Monoidal.Tensor
open import Poly.Closed.Hom.Base

--------------------------------------------------------------------------------

curryₚ-uncurryₚ : ∀{P Q R : Poly} → (f : P ⇒ [ Q , R ]) → curryₚ (uncurryₚ f) ≡ f
curryₚ-uncurryₚ f = ⇒-path (funext λ p-base → ⇒-path refl refl) refl

uncurryₚ-curryₚ : ∀{P Q R : Poly} → (g : P ⊗ Q ⇒ R) → uncurryₚ (curryₚ g) ≡ g
uncurryₚ-curryₚ g = ⇒-path refl refl

curry-iso : ∀{P Q R : Poly} → Iso (P ⊗ Q ⇒ R) (P ⇒ [ Q , R ])
curry-iso = curryₚ , iso uncurryₚ curryₚ-uncurryₚ uncurryₚ-curryₚ

curry-equiv : ∀{P Q R : Poly} → (P ⊗ Q ⇒ R) ≃ (P ⇒ [ Q , R ])
curry-equiv = Iso→Equiv curry-iso

curry-path : ∀{P Q R : Poly} → (P ⊗ Q ⇒ R) ≡ (P ⇒ [ Q , R ])
curry-path = ua curry-equiv

hom-is-set-poly : ∀{P Q : Poly} → is-set-poly P → is-set-poly Q → is-set-poly [ P , Q ]
hom-is-set-poly P-set Q-set .base-set = ⇒-is-set P-set Q-set
hom-is-set-poly P-set Q-set .fiber-set f =
  Σ-is-hlevel 2 (P-set .base-set) λ p-base → Q-set .fiber-set (f .map-base p-base)

-- | A lens out of a tensor is its curried form followed by applyₚ.
applyₚ-curryₚ : ∀{P Q R : Poly} → (g : P ⊗ Q ⇒ R) → g ≡ ⊗-first (curryₚ g) ⨟ₚ applyₚ
applyₚ-curryₚ g = ⇒-path refl refl

-- | A lens into [ Q , R ] is the curried form of itself followed by applyₚ.
curryₚ-η : ∀{P Q R : Poly} → (h : P ⇒ [ Q , R ]) → h ≡ curryₚ (⊗-first h ⨟ₚ applyₚ)
curryₚ-η h = ⇒-path (funext (λ x → ⇒-path refl refl)) refl

-- | curryₚ g is the only lens that gives back g when followed by applyₚ.
curryₚ-unique : ∀{P Q R : Poly} →
  (g : P ⊗ Q ⇒ R) →
  (h : P ⇒ [ Q , R ]) →
  g ≡ ⊗-first h ⨟ₚ applyₚ →
  h ≡ curryₚ g
curryₚ-unique g h prf =  curryₚ-η h ∙ sym (ap curryₚ prf)

-- | A lens composed in front of a tensor can move outside of curryₚ.
curryₚ-natural : ∀{P Q R S : Poly} →
  (f : S ⇒ P) →
  (g : P ⊗ Q ⇒ R) →
  curryₚ (⊗-first f ⨟ₚ g) ≡ f ⨟ₚ curryₚ g
curryₚ-natural f g = ⇒-path (funext (λ x → ⇒-path refl refl)) refl

-- | A lens composed in front of a curried lens can move outside of uncurryₚ.
uncurryₚ-natural : ∀{P Q R S : Poly} →
  (f : S ⇒ P) →
  (h : P ⇒ [ Q , R ]) →
  uncurryₚ (f ⨟ₚ h) ≡ ⊗-first f ⨟ₚ uncurryₚ h
uncurryₚ-natural f h = ⇒-path refl refl
