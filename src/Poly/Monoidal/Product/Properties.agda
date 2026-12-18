module Poly.Monoidal.Product.Properties where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Category.Monoidal
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Product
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

bifunctor-× : Bifunctor _×ₚ_
bifunctor-× .Bifunctor.bimap = _×⇒_
bifunctor-× .Bifunctor.identity = ×⇒-id
bifunctor-× .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ×⇒-⨟ₚ f g h j

--------------------------------------------------------------------------------
-- Monoidal structure

×-unit-l-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ×-unit-l .fwd ⨟ₚ f ≡ ×-second f ⨟ₚ ×-unit-l .fwd
×-unit-l-natural f = ⇒-path refl refl

×-unit-r-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ×-unit-r .fwd ⨟ₚ f ≡ ×-first f ⨟ₚ ×-unit-r .fwd
×-unit-r-natural f = ⇒-path refl refl

×-assoc-natural
  : ∀{P P' Q Q' R R' : Poly}
  → (f : P ⇒ P') → (g : Q ⇒ Q') → (h : R ⇒ R')
  → f ×⇒ (g ×⇒ h) ⨟ₚ ×-assoc .fwd ≡ ×-assoc .fwd ⨟ₚ (f ×⇒ g) ×⇒ h
×-assoc-natural f g h = ⇒-path refl (funext (λ base → funext (⊎-elim (⊎-elim (λ p-fib → refl) λ q-fib → refl) λ r-fib → refl)))

×-triangle
  : ∀{P Q : Poly}
  → ×-second {P = P} (×-unit-l {P = Q} .fwd) ≡ ×-assoc .fwd ⨟ₚ ×-first (×-unit-r .fwd)
×-triangle = ⇒-path refl (funext (λ base → funext (⊎-elim (λ p-fib → refl) λ q-fib → refl)))

×-pentagon
  : ∀{P Q R S : Poly}
  → ×-assoc {P = P} {Q = Q} {R = R ×ₚ S}.fwd ⨟ₚ ×-assoc .fwd
  ≡ ×-second (×-assoc .fwd) ⨟ₚ ×-assoc .fwd ⨟ₚ ×-first (×-assoc .fwd)
×-pentagon = ⇒-path refl (funext (λ base → funext (⊎-elim (⊎-elim (⊎-elim (λ p-fib → refl) λ q-fib → refl) λ r-fib → refl) λ s-fib → refl)))

monoidal-structure-× : MonoidalStructure _×ₚ_ 𝟙
monoidal-structure-× .MonoidalStructure.bifunctor = bifunctor-×
monoidal-structure-× .MonoidalStructure.unitor-l = ×-unit-l
monoidal-structure-× .MonoidalStructure.unitor-r = ×-unit-r
monoidal-structure-× .MonoidalStructure.associator = ×-assoc
monoidal-structure-× .MonoidalStructure.unitor-l-natural = ×-unit-l-natural
monoidal-structure-× .MonoidalStructure.unitor-r-natural = ×-unit-r-natural
monoidal-structure-× .MonoidalStructure.associator-natural = ×-assoc-natural
monoidal-structure-× .MonoidalStructure.triangle = ×-triangle
monoidal-structure-× .MonoidalStructure.pentagon = ×-pentagon

--------------------------------------------------------------------------------
-- Comonoid structure

×-left-counit
  : ∀{P : Poly}
  → ×-comultiply {P} ⨟ₚ ×-counit ×⇒ idₚ ≡ ×-unit-l .bwd
×-left-counit = ⇒-path refl (funext (λ p-base → funext (⊎-elim (λ ()) λ p-fib → refl)))

×-right-counit
  : ∀{P : Poly}
  → ×-comultiply {P} ⨟ₚ idₚ ×⇒ ×-counit ≡ ×-unit-r .bwd
×-right-counit = ⇒-path refl (funext (λ p-base → funext (⊎-elim (λ p-fib → refl) (λ ()))))

×-coassociativity
  : ∀{P : Poly}
  → ×-comultiply {P} ⨟ₚ idₚ ×⇒ ×-comultiply ≡ ×-comultiply ⨟ₚ ×-comultiply ×⇒ idₚ ⨟ₚ ×-assoc .bwd
×-coassociativity = ⇒-path (funext (λ p-base → refl)) (funext (λ p-base → funext (⊎-elim (λ p-fib → refl) (⊎-elim (λ p-fib → refl) λ p-fib → refl))))

×-comonoid : ∀{P : Poly} → Comonoid monoidal-structure-× P
×-comonoid .counit = ×-counit
×-comonoid .comultiply = ×-comultiply
×-comonoid .left-counit = ×-left-counit
×-comonoid .right-counit = ×-right-counit
×-comonoid .coassociativity = ×-coassociativity

--------------------------------------------------------------------------------
-- Extension

-- | The functor of a product of polynomials is the product of their functors, as a path.
×ₚ-⟦⟧-path : ∀{P Q : Poly} → ⟦ P ×ₚ Q ⟧ ≡ λ X → (⟦ P ⟧ X × ⟦ Q ⟧ X)
×ₚ-⟦⟧-path {P = P} {Q = Q} = funext (λ X → ua (×ₚ-⟦⟧ {P = P} {Q = Q}))
