module Poly.Functor.Properties where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Map
open import Poly.Functor.Base

--------------------------------------------------------------------------------

⟦⟧-monomial : ∀{S T : Type} → ⟦ monomial S T ⟧ ≡ (λ X → S × (T → X))
⟦⟧-monomial = refl

-- | mapₚ respects the composition of functions.
mapₚ-∘
  : ∀ {P : Poly} {S X Y : Type} (a : ⟦ P ⟧ S) (g : S → X) (h : X → Y)
  → mapₚ {P = P} h (mapₚ {P = P} g a) ≡ mapₚ {P = P} (h ∘ g) a
mapₚ-∘ a g h = refl

-- | mapₚ of the identity function is the identity.
mapₚ-id : ∀{P : Poly} {A : Type} → (x : ⟦ P ⟧ A) → mapₚ {P = P} id x ≡ x
mapₚ-id x = refl

-- | The natural transformation of a lens commutes with mapₚ.
⟨$⟩-natural
  : ∀ {P Q : Poly} {X Y : Type} (φ : P ⇒ Q) (h : X → Y) (x : ⟦ P ⟧ X)
  → (φ ⟨$⟩ mapₚ {P = P} h x) ≡ mapₚ {P = Q} h (φ ⟨$⟩ x)
⟨$⟩-natural φ h x = refl

-- | The identity lens acts as the identity function.
idₚ-component : ∀{P : Poly} {A : Type} → (x : ⟦ P ⟧ A) → (idₚ {P = P} ⟨$⟩ x ≡ x)
idₚ-component x = refl

--------------------------------------------------------------------------------
-- Extension as a path

-- | The functor of the identity polynomial is equal to the identity functor, as a path.
⟦⟧-𝕐-path : ⟦ 𝕐 ⟧ ≡ id
⟦⟧-𝕐-path = funext λ X → ua ⟦⟧-𝕐

-- | The functor of a representable polynomial is the representable functor, as a path.
⟦⟧-𝕐^-path : ∀{T : Type} → ⟦ 𝕐^ T ⟧ ≡ (λ X → T → X)
⟦⟧-𝕐^-path = funext (λ X → ua ⟦⟧-𝕐^)

-- | The functor of a constant polynomial is the constant functor, as a path.
⟦⟧-constant-path : ∀{S : Type} → ⟦ constant S ⟧ ≡ λ _ → S
⟦⟧-constant-path = funext (λ X → ua ⟦⟧-constant)
