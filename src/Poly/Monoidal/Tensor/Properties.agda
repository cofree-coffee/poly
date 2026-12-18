module Poly.Monoidal.Tensor.Properties where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Category.Monoidal
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Tensor
open import Poly.Prelude

--------------------------------------------------------------------------------

⊗-is-set-poly : ∀{P Q : Poly} → is-set-poly P → is-set-poly Q → is-set-poly (P ⊗ Q)
⊗-is-set-poly P-set Q-set .base-set = ×-is-hlevel 2 (P-set .base-set) (Q-set .base-set)
⊗-is-set-poly P-set Q-set .fiber-set (p-base , q-base) =
  ×-is-hlevel 2 (P-set .fiber-set p-base) (Q-set .fiber-set q-base)

--------------------------------------------------------------------------------
-- Bifunctor

⊗⇒-id : ∀{P Q : Poly} → idₚ {P = P} ⊗⇒ idₚ {P = Q} ≡ idₚ
⊗⇒-id = ⇒-path refl refl

⊗⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ⊗⇒ (h ⨟ₚ j) ≡ f ⊗⇒ h ⨟ₚ g ⊗⇒ j
⊗⇒-⨟ₚ f g h j = ⇒-path refl refl

bifunctor-⊗ : Bifunctor _⊗_
bifunctor-⊗ .Bifunctor.bimap = _⊗⇒_
bifunctor-⊗ .Bifunctor.identity = ⊗⇒-id
bifunctor-⊗ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ⊗⇒-⨟ₚ f g h j

--------------------------------------------------------------------------------
-- Monoidal structure

⊗-unit-l-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ⊗-unit-l .fwd ⨟ₚ f ≡ ⊗-second f ⨟ₚ ⊗-unit-l .fwd
⊗-unit-l-natural f = ⇒-path refl refl

⊗-unit-r-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ⊗-unit-r .fwd ⨟ₚ f ≡ ⊗-first f ⨟ₚ ⊗-unit-r .fwd
⊗-unit-r-natural f = ⇒-path refl refl

⊗-assoc-natural
  : ∀{P P' Q Q' R R' : Poly}
  → (f : P ⇒ P') → (g : Q ⇒ Q') → (h : R ⇒ R')
  → f ⊗⇒ (g ⊗⇒ h) ⨟ₚ ⊗-assoc .fwd ≡ ⊗-assoc .fwd ⨟ₚ (f ⊗⇒ g) ⊗⇒ h
⊗-assoc-natural f g h = ⇒-path refl refl

⊗-triangle
  : ∀{P Q : Poly}
  → ⊗-second {P = P} (⊗-unit-l {P = Q} .fwd) ≡ ⊗-assoc .fwd ⨟ₚ ⊗-first (⊗-unit-r .fwd)
⊗-triangle = ⇒-path refl refl

⊗-pentagon
  : ∀{P Q R S : Poly}
  → ⊗-assoc {P = P} {Q = Q} {R = R ⊗ S} .fwd ⨟ₚ ⊗-assoc .fwd
  ≡ ⊗-second (⊗-assoc .fwd) ⨟ₚ ⊗-assoc .fwd ⨟ₚ ⊗-first (⊗-assoc .fwd)
⊗-pentagon = ⇒-path refl refl

monoidal-structure-⊗ : MonoidalStructure _⊗_ 𝕐
monoidal-structure-⊗ .MonoidalStructure.bifunctor = bifunctor-⊗
monoidal-structure-⊗ .MonoidalStructure.unitor-l = ⊗-unit-l
monoidal-structure-⊗ .MonoidalStructure.unitor-r = ⊗-unit-r
monoidal-structure-⊗ .MonoidalStructure.associator = ⊗-assoc
monoidal-structure-⊗ .MonoidalStructure.unitor-l-natural = ⊗-unit-l-natural
monoidal-structure-⊗ .MonoidalStructure.unitor-r-natural = ⊗-unit-r-natural
monoidal-structure-⊗ .MonoidalStructure.associator-natural = ⊗-assoc-natural
monoidal-structure-⊗ .MonoidalStructure.triangle = ⊗-triangle
monoidal-structure-⊗ .MonoidalStructure.pentagon = ⊗-pentagon

--------------------------------------------------------------------------------
-- Day convolution

-- | The functor of a tensor is a retract of the Day convolution.
-- | The other round trip needs the coend quotient, which 'day' does not have.
⊗-⟦⟧-from-to
  : ∀{P Q : Poly} {X : Type} (x : ⟦ P ⊗ Q ⟧ X)
  → ⊗-⟦⟧-from {P = P} {Q = Q} (⊗-⟦⟧-to {P = P} {Q = Q} x) ≡ x
⊗-⟦⟧-from-to ((p-base , q-base) , f) = refl
